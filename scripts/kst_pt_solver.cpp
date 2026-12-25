#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

struct Edge { int u, v; };

struct Graph {
    int n = 0;
    uint64_t adj[64] = {};
    Edge edges[128] = {};
    int m = 0;

    void clear(int n_) {
        n = n_;
        m = 0;
        std::memset(adj, 0, sizeof(adj));
    }
    inline bool has_edge(int u, int v) const {
        return (adj[u] & (1ULL << v)) != 0ULL;
    }
    inline void add_edge(int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
        edges[m++] = {std::min(u, v), std::max(u, v)};
    }
    inline void toggle_bits(int u, int v) {
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }
    bool verify_simple_4reg() const {
        if (m != 2 * n) return false;
        for (int u = 0; u < n; ++u) {
            if ((adj[u] & (1ULL << u)) != 0ULL) return false;
            if (__builtin_popcountll(adj[u]) != 4) return false;
            uint64_t mask = adj[u];
            while (mask) {
                int v = __builtin_ctzll(mask);
                mask &= (mask - 1ULL);
                if (v >= n || !has_edge(v, u)) return false;
            }
        }
        return true;
    }
};

static inline int compute_b4(int n) {
    return 3 * (n * (n - 1) / 2) - 10 * n;
}

static inline int slow_wiener(int n, const uint64_t adj[64], int& out_d4ex, int& out_p2) {
    const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int total = 0, d4ex = 0, p2 = 0;
    for (int s = 0; s < n; ++s) {
        uint64_t vis = 1ULL << s;
        uint64_t front = vis;
        // dist = 1
        uint64_t n1 = adj[s];
        vis |= n1;
        total += 4;
        // dist = 2
        uint64_t n2 = 0ULL;
        uint64_t f = n1;
        while (f) {
            int u = __builtin_ctzll(f);
            f &= (f - 1ULL);
            n2 |= adj[u];
        }
        n2 &= ~vis;
        int c2 = __builtin_popcountll(n2);
        p2 += c2;
        total += 2 * c2;
        vis |= n2;
        front = n2;
        int dist = 2;
        while (front) {
            uint64_t nxt = 0ULL;
            f = front;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                nxt |= adj[u];
            }
            nxt &= ~vis;
            if (!nxt) break;
            ++dist;
            int cnt = __builtin_popcountll(nxt);
            total += dist * cnt;
            if (dist >= 4) d4ex += (dist - 3) * cnt;
            vis |= nxt;
            front = nxt;
        }
        if (vis != full) return -1;
    }
    out_d4ex = d4ex / 2;
    out_p2 = p2 / 2;
    return total / 2;
}
#include "fast.h"


static inline int eval_metrics_full(const Graph& g, int& diam, int& girth, int& p2,
                                    int& d4ex, int& c3, int& c4) {
    const int n = g.n;
    const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int total = 0, p2_2 = 0, d4_2 = 0;
    diam = 0;
    for (int s = 0; s < n; ++s) {
        uint64_t vis = 1ULL << s;
        uint64_t front = vis;
        int dist = 0;
        while (front) {
            uint64_t nxt = 0ULL, f = front;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                nxt |= g.adj[u];
            }
            nxt &= ~vis;
            if (!nxt) break;
            ++dist;
            int cnt = __builtin_popcountll(nxt);
            total += dist * cnt;
            if (dist == 2) p2_2 += cnt;
            if (dist >= 4) d4_2 += (dist - 3) * cnt;
            if (dist > diam) diam = dist;
            vis |= nxt;
            front = nxt;
        }
        if (vis != full) return -1;
    }
    p2 = p2_2 / 2;
    d4ex = d4_2 / 2;
    int tsum = 0;
    for (int u = 0; u < n; ++u) {
        uint64_t nu = g.adj[u] & ~((1ULL << (u + 1)) - 1ULL);
        while (nu) {
            int v = __builtin_ctzll(nu);
            nu &= (nu - 1ULL);
            tsum += __builtin_popcountll(g.adj[u] & g.adj[v]);
        }
    }
    c3 = tsum / 3;
    int c4s = 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            int cn = __builtin_popcountll(g.adj[u] & g.adj[v]);
            c4s += cn * (cn - 1) / 2;
        }
    }
    c4 = c4s / 2;
    int bg = n + 1;
    int da[64], pa[64], q[64];
    for (int s = 0; s < n; ++s) {
        for (int i = 0; i < n; ++i) { da[i] = -1; pa[i] = -1; }
        int h = 0, t = 0;
        da[s] = 0;
        q[t++] = s;
        while (h < t) {
            int u = q[h++];
            if (2 * da[u] + 1 >= bg) continue;
            uint64_t nu = g.adj[u];
            while (nu) {
                int v = __builtin_ctzll(nu);
                nu &= (nu - 1ULL);
                if (da[v] == -1) {
                    da[v] = da[u] + 1;
                    pa[v] = u;
                    q[t++] = v;
                } else if (v != pa[u]) {
                    int cyc = da[u] + da[v] + 1;
                    if (cyc < bg) bg = cyc;
                }
            }
        }
    }
    girth = (bg <= n) ? bg : -1;
    return total / 2;
}

static bool random_4reg(int n, std::mt19937_64& rng, Graph& g) {
    std::vector<int> stubs;
    stubs.reserve(4 * n);
    for (int att = 0; att < 300; ++att) {
        stubs.clear();
        for (int u = 0; u < n; ++u) for (int k = 0; k < 4; ++k) stubs.push_back(u);
        std::shuffle(stubs.begin(), stubs.end(), rng);
        g.clear(n);
        std::vector<Edge> bad;
        for (int i = 0; i < 4 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v)) bad.push_back({u, v});
            else g.add_edge(u, v);
        }
        int guard = 0;
        while (!bad.empty() && guard < 6000) {
            ++guard;
            Edge be = bad.back();
            if (g.m == 0) break;
            int idx = static_cast<int>(rng() % g.m);
            int c = g.edges[idx].u, d = g.edges[idx].v;
            int a = be.u, b = be.v;
            if (a != c && a != d && b != c && b != d &&
                !g.has_edge(a, c) && !g.has_edge(b, d)) {
                bad.pop_back();
                g.toggle_bits(c, d);
                g.edges[idx] = {std::min(a, c), std::max(a, c)};
                g.toggle_bits(a, c);
                g.add_edge(b, d);
            } else if (a != c && a != d && b != c && b != d &&
                       !g.has_edge(a, d) && !g.has_edge(b, c)) {
                bad.pop_back();
                g.toggle_bits(c, d);
                g.edges[idx] = {std::min(a, d), std::max(a, d)};
                g.toggle_bits(a, d);
                g.add_edge(b, c);
            }
        }
        if (bad.empty() && g.verify_simple_4reg()) {
            int d4, p2;
            if (eval_wiener(n, g.adj, d4, p2) > 0) return true;
        }
    }
    return false;
}

static bool random_lift_from(const Graph& base, int mult, std::mt19937_64& rng, Graph& g) {
    int n = base.n * mult;
    if (n > 64) return false;
    g.clear(n);
    std::vector<int> perm(mult);
    for (int i = 0; i < mult; ++i) perm[i] = i;
    for (int ei = 0; ei < base.m; ++ei) {
        int u = base.edges[ei].u, v = base.edges[ei].v;
        std::shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < mult; ++i) g.add_edge(u * mult + i, v * mult + perm[i]);
    }
    int d4, p2;
    return g.verify_simple_4reg() && eval_wiener(n, g.adj, d4, p2) > 0;
}

// Compute mask of vertices involved in d>=4 pairs OR small cycles (C3/C4)
static uint64_t get_bad_vertices(const Graph& g) {
    uint64_t bad = 0ULL;
    const int n = g.n;
    for (int s = 0; s < n; ++s) {
        uint64_t vis = 1ULL << s;
        uint64_t front = vis;
        int dist = 0;
        while (front) {
            uint64_t nxt = 0ULL, f = front;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                nxt |= g.adj[u];
            }
            nxt &= ~vis;
            if (!nxt) break;
            ++dist;
            if (dist >= 4) {
                bad |= nxt;
                bad |= (1ULL << s);
            }
            vis |= nxt;
            front = nxt;
        }
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            int cn = __builtin_popcountll(g.adj[u] & g.adj[v]);
            if (cn >= 2) {
                bad |= (1ULL << u) | (1ULL << v);
            } else if (cn == 1 && g.has_edge(u, v)) {
                bad |= (1ULL << u) | (1ULL << v);
            }
        }
    }
    return bad;
}

// Exhaustive 2-edge switch steepest descent around bad vertices (plus optional full pass)
static int exact_2opt_descent(Graph& g, int cur_W, bool full_if_stuck) {
    const int m = g.m;
    while (true) {
        uint64_t bad = get_bad_vertices(g);
        if (bad == 0ULL) return cur_W;
        int best_W = cur_W;
        int bi1 = -1, bi2 = -1, bnu = -1, bnv = -1;
        auto scan = [&](bool only_bad) {
            for (int i1 = 0; i1 < m; ++i1) {
                int u = g.edges[i1].u, v = g.edges[i1].v;
                if (only_bad && !(bad & ((1ULL << u) | (1ULL << v)))) continue;
                for (int i2 = i1 + 1; i2 < m; ++i2) {
                    int x = g.edges[i2].u, y = g.edges[i2].v;
                    if (u == x || u == y || v == x || v == y) continue;
                    for (int fl = 0; fl < 2; ++fl) {
                        int nu = fl ? y : x, nv = fl ? x : y;
                        if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
                        g.toggle_bits(u, v); g.toggle_bits(x, y);
                        g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                        int d4, p2;
                        int nw = eval_wiener(g.n, g.adj, d4, p2);
                        g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                        g.toggle_bits(u, v); g.toggle_bits(x, y);
                        if (nw > 0 && nw < best_W) {
                            best_W = nw;
                            bi1 = i1; bi2 = i2; bnu = nu; bnv = nv;
                        }
                    }
                }
            }
        };
        scan(true);
        if (best_W == cur_W && full_if_stuck) scan(false);
        if (best_W < cur_W) {
            int u = g.edges[bi1].u, v = g.edges[bi1].v;
            int x = g.edges[bi2].u, y = g.edges[bi2].v;
            g.toggle_bits(u, v); g.toggle_bits(x, y);
            g.toggle_bits(u, bnu); g.toggle_bits(v, bnv);
            g.edges[bi1] = {std::min(u, bnu), std::max(u, bnu)};
            g.edges[bi2] = {std::min(v, bnv), std::max(v, bnv)};
            cur_W = best_W;
        } else {
            break;
        }
    }
    return cur_W;
}

static void save_graph_json(const std::string& path, const Graph& g, int W, int B4, int delta,
                            int diam, int girth, int p2, int d4ex, int c3, int c4, double sec,
                            const std::string& note) {
    std::ofstream out(path);
    out << "{\n";
    out << "  \"n\": " << g.n << ", \"m\": " << g.m << ", \"B4\": " << B4
        << ", \"threshold\": " << (B4 + 2*g.n - (g.n>=46 ? 65 : 66)) << ", \"W\": " << W << ", \"delta\": " << delta
        << ", \"hit\": " << (delta <= 2*g.n - (g.n>=46 ? 65 : 66) ? "true" : "false")
        << ", \"diameter\": " << diam << ", \"girth\": " << girth
        << ", \"p2\": " << p2 << ", \"d4_plus_excess\": " << d4ex
        << ", \"c3_count\": " << c3 << ", \"c4_count\": " << c4
        << ", \"found_sec\": " << std::fixed << std::setprecision(4) << sec
        << ", \"note\": \"" << note << "\",\n";
    out << "  \"adj\": [\n";
    for (int u = 0; u < g.n; ++u) {
        out << "    [";
        uint64_t nu = g.adj[u];
        bool first = true;
        while (nu) {
            int v = __builtin_ctzll(nu);
            nu &= (nu - 1ULL);
            if (!first) out << ", ";
            out << v;
            first = false;
        }
        out << "]" << (u + 1 < g.n ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}

// Fast targeted move: pick an edge near a d>=4 pair (with 50% prob) and random edge
static inline bool propose_2switch(
    Graph& g, std::mt19937_64& rng, const std::vector<int>& bad_edges,
    int& i1, int& i2, int& u, int& v, int& x, int& y, int& nu, int& nv) {
    for (int tr = 0; tr < 4; ++tr) {
        if (!bad_edges.empty() && (rng() & 1ULL)) {
            i1 = bad_edges[rng() % bad_edges.size()];
        } else {
            i1 = static_cast<int>(rng() % g.m);
        }
        i2 = static_cast<int>(rng() % g.m);
        if (i1 == i2) continue;
        u = g.edges[i1].u; v = g.edges[i1].v;
        x = g.edges[i2].u; y = g.edges[i2].v;
        if (u == x || u == y || v == x || v == y) continue;
        nu = (rng() & 1ULL) ? y : x;
        nv = (nu == x) ? y : x;
        if (!g.has_edge(u, nu) && !g.has_edge(v, nv)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    int n = 43;
    int threads = 24;
    double time_limit = 180.0;
    int stop_delta = 6;
    int target_delta = 6;
    uint64_t seed = 987654321ULL;
    std::string out_path = "receipts/kst_pt_n43.json";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--sec" && i + 1 < argc) time_limit = std::stod(argv[++i]);
        else if (a == "--stop-delta" && i + 1 < argc) stop_delta = std::stoi(argv[++i]);
        else if (a == "--target-delta" && i + 1 < argc) target_delta = std::stoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::stoull(argv[++i]);
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    if(n<12 || n>60 || threads<1 || time_limit<=0) return 2;
    const int B4 = compute_b4(n);
    auto t0 = std::chrono::steady_clock::now();

    std::atomic<bool> stop_flag{false};
    std::atomic<int> global_best_W{std::numeric_limits<int>::max()};
    std::atomic<uint64_t> total_evals{0};
    std::mutex best_mtx;
    Graph best_g;

    // 4-regular base graphs for lifts (for divisible n)
    Graph K5; K5.clear(5);
    for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) K5.add_edge(i, j);
    Graph K44; K44.clear(8);
    for (int i = 0; i < 4; ++i) for (int j = 4; j < 8; ++j) K44.add_edge(i, j);

    auto report_best = [&](const Graph& g, int w, int tid, const std::string& note) {
        if (w >= global_best_W.load(std::memory_order_relaxed)) return;
        std::lock_guard<std::mutex> lk(best_mtx);
        if (w < global_best_W.load(std::memory_order_relaxed)) {
            int diam, girth, p2, d4ex, c3, c4;
            int vw = eval_metrics_full(g, diam, girth, p2, d4ex, c3, c4);
            if (vw > 0 && g.verify_simple_4reg() && vw < global_best_W.load()) {
                global_best_W.store(vw);
                best_g = g;
                double now_s = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t0).count();
                int del = vw - B4;
                std::cout << "[n=" << n << " BEST] W=" << vw << " delta=" << del
                          << " diam=" << diam << " g=" << girth
                          << " c3=" << c3 << " c4=" << c4 << " d4ex=" << d4ex
                          << " t=" << std::fixed << std::setprecision(2) << now_s
                          << "s tid=" << tid << " (" << note << ")\n" << std::flush;
                save_graph_json(out_path, g, vw, B4, del, diam, girth, p2, d4ex, c3, c4, now_s, note);
                if (del <= target_delta) {
                    stop_flag.store(true, std::memory_order_relaxed);
                }
            }
        }
    };

    // Each thread runs a 4-replica parallel tempering ensemble OR deep tabu-like SA
    auto worker = [&](int tid) {
        std::mt19937_64 rng(seed + static_cast<uint64_t>(n) * 999983ULL +
                            static_cast<uint64_t>(tid) * 0xbf58476d1ce4e5b9ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        uint64_t levals = 0;

        // Replica temperatures (geometric ladder covering refinement to barrier-crossing)
        static constexpr int R = 4;
        double temps[R];
        if (tid % 3 == 0) { temps[0] = 0.25; temps[1] = 0.55; temps[2] = 1.05; temps[3] = 2.00; }
        else if (tid % 3 == 1) { temps[0] = 0.35; temps[1] = 0.75; temps[2] = 1.40; temps[3] = 2.60; }
        else { temps[0] = 0.18; temps[1] = 0.42; temps[2] = 0.85; temps[3] = 1.65; }

        int epoch = 0;
        while (!stop_flag.load(std::memory_order_relaxed)) {
            double el = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (el >= time_limit) break;

            Graph rep[R];
            int rep_W[R];
            int rep_d4[R];
            int rep_p2[R];
            std::vector<int> bad_edges[R];

            // Initialize replicas from diverse seeds
            for (int r = 0; r < R; ++r) {
                bool ok = false;
                if (r == 2 && epoch%3==0)
                    ok=seed_cycle(n,rng,rep[r],n%2==0 && (rng()&1));
                else if (n % 5 == 0 && (r == 0)) ok = random_lift_from(K5, n / 5, rng, rep[r]);
                else if (n % 8 == 0 && (r == 1)) ok = random_lift_from(K44, n / 8, rng, rep[r]);
                if (!ok) ok = random_4reg(n, rng, rep[r]);
                if (!ok) return;
                rep_W[r] = eval_wiener(n, rep[r].adj, rep_d4[r], rep_p2[r]);
            }

            // Warm start: quick descent on all replicas
            for (int r = 0; r < R; ++r) {
                // Random greedy warm-down
                for (int it = 0; it < 3000; ++it) {
                    int i1 = static_cast<int>(rng() % rep[r].m);
                    int i2 = static_cast<int>(rng() % rep[r].m);
                    if (i1 == i2) continue;
                    int u = rep[r].edges[i1].u, v = rep[r].edges[i1].v;
                    int x = rep[r].edges[i2].u, y = rep[r].edges[i2].v;
                    if (u == x || u == y || v == x || v == y) continue;
                    int nu = (rng() & 1ULL) ? y : x;
                    int nv = (nu == x) ? y : x;
                    if (rep[r].has_edge(u, nu) || rep[r].has_edge(v, nv)) continue;
                    rep[r].toggle_bits(u, v); rep[r].toggle_bits(x, y);
                    rep[r].toggle_bits(u, nu); rep[r].toggle_bits(v, nv);
                    int nd4, np2;
                    int nw = eval_wiener(n, rep[r].adj, nd4, np2);
                    ++levals;
                    if (nw > 0 && nw <= rep_W[r]) {
                        rep[r].edges[i1] = {std::min(u, nu), std::max(u, nu)};
                        rep[r].edges[i2] = {std::min(v, nv), std::max(v, nv)};
                        rep_W[r] = nw; rep_d4[r] = nd4; rep_p2[r] = np2;
                    } else {
                        rep[r].toggle_bits(u, nu); rep[r].toggle_bits(v, nv);
                        rep[r].toggle_bits(u, v); rep[r].toggle_bits(x, y);
                    }
                }
                report_best(rep[r], rep_W[r], tid, "pt_warm");
            }

            // Run Parallel Tempering for 2,000,000 moves per epoch
            int best_epoch_W = rep_W[0];
            int steps_since_imp = 0;
            const int max_steps_epoch = 600000;
            for (int step = 0; step < max_steps_epoch; ++step) {
                if ((step & 1023) == 0) {
                    if (stop_flag.load(std::memory_order_relaxed)) break;
                    double e2 = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    if (e2 >= time_limit) break;
                    // Refresh bad_edges for coldest replica occasionally
                    if (rep_W[0] <= B4 + 30) {
                        uint64_t bad = get_bad_vertices(rep[0]);
                        bad_edges[0].clear();
                        for (int i = 0; i < rep[0].m; ++i) {
                            if (bad & ((1ULL << rep[0].edges[i].u) | (1ULL << rep[0].edges[i].v)))
                                bad_edges[0].push_back(i);
                        }
                    } else {
                        bad_edges[0].clear();
                    }
                }

                for (int r = 0; r < R; ++r) {
                    int i1, i2, u, v, x, y, nu, nv;
                    if (!propose_2switch(rep[r], rng, (r == 0 ? bad_edges[0] : bad_edges[r]),
                                         i1, i2, u, v, x, y, nu, nv)) continue;
                    rep[r].toggle_bits(u, v); rep[r].toggle_bits(x, y);
                    rep[r].toggle_bits(u, nu); rep[r].toggle_bits(v, nv);
                    int nd4, np2;
                    int nw = eval_wiener(n, rep[r].adj, nd4, np2);
                    ++levals;
                    if (nw > 0) {
                        int dW = nw - rep_W[r];
                        if (dW <= 0 || u01(rng) < std::exp(-static_cast<double>(dW) / temps[r])) {
                            rep[r].edges[i1] = {std::min(u, nu), std::max(u, nu)};
                            rep[r].edges[i2] = {std::min(v, nv), std::max(v, nv)};
                            rep_W[r] = nw; rep_d4[r] = nd4; rep_p2[r] = np2;
                            if (nw < best_epoch_W) {
                                best_epoch_W = nw;
                                steps_since_imp = 0;
                            }
                            if (nw < global_best_W.load(std::memory_order_relaxed)) {
                                report_best(rep[r], nw, tid, "pt_ep" + std::to_string(epoch));
                            }
                            // Trigger exact 2-opt steepest descent when close to target!
                            if (nw <= B4 + stop_delta + 6) {
                                Graph tmp = rep[r];
                                int pw = exact_2opt_descent(tmp, nw, true);
                                if (pw < global_best_W.load(std::memory_order_relaxed)) {
                                    report_best(tmp, pw, tid, "pt_exact2opt");
                                }
                            }
                            continue;
                        }
                    }
                    rep[r].toggle_bits(u, nu); rep[r].toggle_bits(v, nv);
                    rep[r].toggle_bits(u, v); rep[r].toggle_bits(x, y);
                }

                // Replica exchange every 16 steps
                if ((step & 15) == 0) {
                    int r = static_cast<int>(rng() % (R - 1));
                    double b1 = 1.0 / temps[r];
                    double b2 = 1.0 / temps[r + 1];
                    double logp = (b1 - b2) * static_cast<double>(rep_W[r] - rep_W[r + 1]);
                    if (logp >= 0.0 || u01(rng) < std::exp(logp)) {
                        std::swap(rep[r], rep[r + 1]);
                        std::swap(rep_W[r], rep_W[r + 1]);
                        std::swap(rep_d4[r], rep_d4[r + 1]);
                        std::swap(rep_p2[r], rep_p2[r + 1]);
                    }
                }
                ++steps_since_imp;
                if (steps_since_imp > 150000) break;
            }
            ++epoch;
        }
        total_evals.fetch_add(levals, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    pool.reserve(threads);
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    double elapsed = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();
    int bw = global_best_W.load();
    std::cout << "[PT n=" << n << "] done in " << std::fixed << std::setprecision(2) << elapsed
              << "s | evals=" << total_evals.load()
              << " | B4=" << B4 << " thr=" << (B4 + stop_delta)
              << " | best W=" << bw << " delta=" << (bw - B4)
              << " | hit=" << (bw <= B4 + stop_delta ? "YES" : "NO") << "\n";
    return (bw <= B4 + stop_delta) ? 0 : 1;
}
