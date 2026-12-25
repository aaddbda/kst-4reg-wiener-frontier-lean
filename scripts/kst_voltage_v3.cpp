// Cyclic-cover / voltage-graph SA solver for 4-regular graphs (supports odd f for odd n=47,49).
// Full orbits have q vertices. For q=2, each fixed vertex gets 2 incident orbits.
// For q=4, each fixed vertex gets 1 incident orbit.
// Integer/double math only. Compile with: g++ -std=c++17 -O3 -pthread -Wall -Wextra

#define main pt_main
#include "kst_pt_solver.cpp"
#undef main

struct Link { int a, b, z; };

struct Cover {
    int m = 0, q = 0, f = 0, n = 0, r = 0;
    Link links[80] = {};
    uint64_t rows[64] = {};
    int id(int a, int i) const { return a < m ? a * q + i : m * q + a - m; }
    bool flip(Link l, bool del) {
        if (l.a >= m && l.b >= m) return false;
        if (l.a == l.b && (2 * l.z) % q == 0) return false;
        for (int i = 0; i < q; ++i) {
            int u = id(l.a, i);
            int v = id(l.b, (i + l.z) % q);
            if (!i && ((rows[u] >> v) & 1ULL) != static_cast<uint64_t>(del)) return false;
            rows[u] ^= 1ULL << v;
            rows[v] ^= 1ULL << u;
        }
        return true;
    }
    int energy() const {
        int val = 0;
        for (int a = 0; a < m + f; ++a) {
            int u = id(a, 0);
            uint64_t b2 = rows[u] | gather4(rows[u], rows);
            uint64_t b3 = b2;
            for (uint64_t x = b2 & ~rows[u]; x; x &= x - 1ULL)
                b3 |= rows[__builtin_ctzll(x)];
            val += (17 - __builtin_popcountll(b2) + n - __builtin_popcountll(b3)) *
                   (a < m ? q : 1);
        }
        return val / 2;
    }
    bool init(int N, int Q, int F, std::mt19937_64& rnd) {
        q = Q; n = N; f = F; m = (n - f) / q;
        std::vector<int> st;
        for (int a = 0; a < m; ++a)
            for (int i = 0; i < 4; ++i) st.push_back(a);
        for (int j = 0; j < f; ++j)
            for (int i = 0; i < 4 / q; ++i) st.push_back(m + j);
        if (st.size() % 2 != 0) return false;
        r = static_cast<int>(st.size() / 2);
        for (int it = 0; it < 400; ++it) {
            std::fill(rows, rows + n, 0ULL);
            std::shuffle(st.begin(), st.end(), rnd);
            int i = 0;
            for (; i < r; ++i) {
                links[i] = {st[2 * i], st[2 * i + 1], static_cast<int>(rnd() % q)};
                if (!flip(links[i], false)) break;
            }
            if (i == r) return true;
        }
        return false;
    }
    bool step(int& e, double t, std::mt19937_64& rnd) {
        int i = static_cast<int>(rnd() % r);
        int j = static_cast<int>(rnd() % r);
        if (i == j) return false;
        Link x = links[i], y = links[j];
        if (rnd() & 1ULL) std::swap(y.a, y.b);
        Link p = {x.a, y.b, static_cast<int>(rnd() % q)};
        Link s = {y.a, x.b, static_cast<int>(rnd() % q)};
        if (rnd() % 4 == 0) { p = x; p.z = static_cast<int>(rnd() % q); s = links[j]; }
        flip(links[i], true); flip(links[j], true);
        if (flip(p, false)) {
            if (flip(s, false)) {
                int w = energy();
                if (w <= e || std::generate_canonical<double, 53>(rnd) < std::exp((e - w) / t)) {
                    e = w; links[i] = p; links[j] = s; return true;
                }
                flip(s, true);
            }
            flip(p, true);
        }
        flip(links[i], false); flip(links[j], false);
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "Usage: " << argv[0] << " <n> <q> <f> <rounds> <out_json> [target_W=0]\n";
        return 2;
    }
    int n = std::stoi(argv[1]);
    int q = std::stoi(argv[2]);
    int f = std::stoi(argv[3]);
    int rounds = std::stoi(argv[4]);
    std::string out_json = argv[5];
    int target_W = (argc >= 7) ? std::stoi(argv[6]) : 0;
    if (n < 43 || n > 60 || q < 2 || q > 12 || f < 0 || f > 9 || (n - f) % q != 0) return 2;
    if (f > 0 && q != 2 && q != 4) return 2;

    std::atomic<int> best_delta{1000000};
    std::atomic<bool> stop{false};
    std::mutex mtx;
    int B4 = compute_b4(n);
    auto start = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rnd(0x77712345ULL + tid * 999983ULL + n * 101ULL + q * 1009ULL + f * 10007ULL);
        for (int ep = tid; ep < rounds && !stop.load(std::memory_order_relaxed); ep += 24) {
            Cover c;
            if (!c.init(n, q, f, rnd)) continue;
            int e = c.energy();
            double t = (0.65 + 0.30 * (ep % 5)) * q;
            for (int i = 0; i < 120000; ++i) {
                t *= 0.999972;
                if (!c.step(e, t, rnd)) continue;
                if (e >= best_delta.load(std::memory_order_relaxed)) continue;
                Graph g; g.clear(n);
                for (int u = 0; u < n; ++u)
                    for (int v = 0; v < u; ++v)
                        if ((c.rows[u] >> v) & 1ULL) g.add_edge(u, v);
                if (!g.verify_simple_4reg()) continue;
                int diam, girth, p2, d4, c3, c4;
                int w = eval_metrics_full(g, diam, girth, p2, d4, c3, c4);
                if (w <= 0) continue;
                int d = w - B4;
                std::lock_guard<std::mutex> lk(mtx);
                if (d < best_delta.load()) {
                    best_delta.store(d);
                    double dt = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - start).count();
                    std::string tag = "cover_v3_" + std::to_string(n) + "_" +
                                      std::to_string(q) + "_" + std::to_string(f);
                    std::cout << "[" << tag << "] ep=" << ep << " i=" << i
                              << " W=" << w << " delta=" << d << " g=" << girth
                              << " diam=" << diam << " t=" << dt << "s" << std::endl;
                    save_graph_json(out_json, g, w, B4, d, diam, girth, p2, d4, c3, c4, dt, tag);
                    if (target_W > 0 && w <= target_W) stop.store(true);
                }
            }
        }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < 24; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();
    std::cout << "done n=" << n << " q=" << q << " f=" << f
              << " best_delta=" << best_delta.load()
              << " best_W=" << (B4 + best_delta.load()) << std::endl;
    return (target_W > 0 && B4 + best_delta.load() <= target_W) ? 0 : 1;
}
