// 24-core hybrid ILS (exhaustive 2-switch steepest descent + d4-biased 3/4-switch kicks)
// and cold-ladder Parallel Tempering (T = {0.18, 0.42, 0.85, 1.65}) solver for KST Conjecture 2.
// Exact 64-bit bitset Wiener evaluation via fast.h (no long-double math).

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
    void rebuild_edges() {
        m = 0;
        for (int u = 0; u < n; ++u) {
            uint64_t mask = adj[u] & ~((1ULL << (u + 1)) - 1ULL);
            while (mask) {
                int v = __builtin_ctzll(mask);
                mask &= (mask - 1ULL);
                edges[m++] = {u, v};
            }
        }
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
        uint64_t n1 = adj[s];
        vis |= n1;
        total += 4;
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
        uint64_t front = n2;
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
            if (cn >= 2) c4s += cn * (cn - 1) / 2;
        }
    }
    c4 = c4s / 2;
    if (c3 > 0) girth = 3;
    else if (c4 > 0) girth = 4;
    else {
        girth = n;
        for (int s = 0; s < n; ++s) {
            int dist[64], par[64];
            std::fill(dist, dist + n, -1);
            std::fill(par, par + n, -1);
            int q[64], qh = 0, qt = 0;
            dist[s] = 0;
            q[qt++] = s;
            while (qh < qt) {
                int u = q[qh++];
                uint64_t mu = g.adj[u];
                while (mu) {
                    int v = __builtin_ctzll(mu);
                    mu &= (mu - 1ULL);
                    if (dist[v] == -1) {
                        dist[v] = dist[u] + 1;
                        par[v] = u;
                        q[qt++] = v;
                    } else if (par[u] != v) {
                        int cyc = dist[u] + dist[v] + 1;
                        if (cyc < girth) girth = cyc;
                    }
                }
            }
        }
    }
    return total / 2;
}

static bool load_graph_json(const std::string& path, int expected_n, Graph& g) {
    std::ifstream ifs(path);
    if (!ifs) return false;
    std::stringstream ss;
    ss << ifs.rdbuf();
    std::string s = ss.str();
    size_t pos = s.find("\"adj\"");
    if (pos == std::string::npos) return false;
    pos = s.find('[', pos);
    if (pos == std::string::npos) return false;
    ++pos;
    std::vector<std::vector<int>> adj;
    while (pos < s.size()) {
        while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\n' || s[pos] == '\r' ||
               s[pos] == '\t' || s[pos] == ',')) ++pos;
        if (pos >= s.size() || s[pos] == ']') break;
        if (s[pos] != '[') return false;
        ++pos;
        std::vector<int> row;
        while (pos < s.size()) {
            while (pos < s.size() && (s[pos] == ' ' || s[pos] == '\n' || s[pos] == '\r' ||
                   s[pos] == '\t' || s[pos] == ',')) ++pos;
            if (pos >= s.size() || s[pos] == ']') { ++pos; break; }
            int val = 0;
            bool any = false;
            while (pos < s.size() && s[pos] >= '0' && s[pos] <= '9') {
                val = val * 10 + (s[pos] - '0');
                ++pos;
                any = true;
            }
            if (!any) return false;
            row.push_back(val);
        }
        adj.push_back(std::move(row));
    }
    if (static_cast<int>(adj.size()) != expected_n) return false;
    g.clear(expected_n);
    for (int u = 0; u < expected_n; ++u) {
        if (adj[u].size() != 4) return false;
        for (int v : adj[u]) {
            if (v < 0 || v >= expected_n || v == u) return false;
            if (u < v) g.add_edge(u, v);
        }
    }
    return g.verify_simple_4reg();
}

static void save_graph_json(const std::string& path, const Graph& g, int W, int B4, int delta,
                            int diam, int girth, int p2, int d4ex, int c3, int c4,
                            double tsec, const std::string& tag) {
    std::ofstream ofs(path);
    if (!ofs) return;
    ofs << "{\n";
    ofs << "  \"n\": " << g.n << ",\n";
    ofs << "  \"m\": " << g.m << ",\n";
    ofs << "  \"B4\": " << B4 << ",\n";
    ofs << "  \"W\": " << W << ",\n";
    ofs << "  \"delta\": " << delta << ",\n";
    ofs << "  \"diameter\": " << diam << ",\n";
    ofs << "  \"girth\": " << girth << ",\n";
    ofs << "  \"p2\": " << p2 << ",\n";
    ofs << "  \"d4_plus_excess\": " << d4ex << ",\n";
    ofs << "  \"c3_count\": " << c3 << ",\n";
    ofs << "  \"c4_count\": " << c4 << ",\n";
    ofs << "  \"found_sec\": " << std::fixed << std::setprecision(4) << tsec << ",\n";
    ofs << "  \"seed_type\": \"" << tag << "\",\n";
    ofs << "  \"adj\": [\n";
    for (int u = 0; u < g.n; ++u) {
        ofs << "    [";
        uint64_t mu = g.adj[u];
        bool first = true;
        while (mu) {
            int v = __builtin_ctzll(mu);
            mu &= (mu - 1ULL);
            if (!first) ofs << ", ";
            ofs << v;
            first = false;
        }
        ofs << "]" << (u + 1 < g.n ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
}

static bool seed_random_4reg(int n, std::mt19937_64& rng, Graph& g) {
    std::vector<int> stubs;
    stubs.reserve(4 * n);
    for (int u = 0; u < n; ++u)
        for (int k = 0; k < 4; ++k) stubs.push_back(u);
    for (int tries = 0; tries < 200; ++tries) {
        g.clear(n);
        std::shuffle(stubs.begin(), stubs.end(), rng);
        bool ok = true;
        for (int i = 0; i < 4 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v)) { ok = false; break; }
            g.add_edge(u, v);
        }
        if (ok && g.verify_simple_4reg()) {
            int tail, p2;
            if (eval_wiener(n, g.adj, tail, p2) > 0) return true;
        }
    }
    return false;
}

static inline bool apply_2sw_dir(Graph& g, int i, int j, int dir,
                                 int& u1, int& v1, int& u2, int& v2,
                                 int& a1, int& b1, int& a2, int& b2) {
    u1 = g.edges[i].u; v1 = g.edges[i].v;
    u2 = g.edges[j].u; v2 = g.edges[j].v;
    if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) return false;
    if (dir == 0) {
        a1 = u1; b1 = u2; a2 = v1; b2 = v2;
    } else {
        a1 = u1; b1 = v2; a2 = v1; b2 = u2;
    }
    if (g.has_edge(a1, b1) || g.has_edge(a2, b2)) return false;
    g.toggle_bits(u1, v1); g.toggle_bits(u2, v2);
    g.toggle_bits(a1, b1); g.toggle_bits(a2, b2);
    return true;
}

static inline void revert_2sw(Graph& g, int u1, int v1, int u2, int v2,
                              int a1, int b1, int a2, int b2) {
    g.toggle_bits(a1, b1); g.toggle_bits(a2, b2);
    g.toggle_bits(u1, v1); g.toggle_bits(u2, v2);
}

static inline bool try_3switch(Graph& g, int i, int j, int k, std::mt19937_64& rng,
                               int& u1, int& v1, int& u2, int& v2, int& u3, int& v3,
                               int& a1, int& b1, int& a2, int& b2, int& a3, int& b3) {
    if (i == j || i == k || j == k) return false;
    u1 = g.edges[i].u; v1 = g.edges[i].v;
    u2 = g.edges[j].u; v2 = g.edges[j].v;
    u3 = g.edges[k].u; v3 = g.edges[k].v;
    uint64_t m = (1ULL << u1) | (1ULL << v1);
    if (m & ((1ULL << u2) | (1ULL << v2))) return false;
    m |= (1ULL << u2) | (1ULL << v2);
    if (m & ((1ULL << u3) | (1ULL << v3))) return false;
    if (rng() & 1ULL) std::swap(u2, v2);
    if (rng() & 1ULL) std::swap(u3, v3);
    a1 = u1; b1 = v2;
    a2 = u2; b2 = v3;
    a3 = u3; b3 = v1;
    if (g.has_edge(a1, b1) || g.has_edge(a2, b2) || g.has_edge(a3, b3)) return false;
    g.toggle_bits(u1, v1); g.toggle_bits(u2, v2); g.toggle_bits(u3, v3);
    g.toggle_bits(a1, b1); g.toggle_bits(a2, b2); g.toggle_bits(a3, b3);
    return true;
}

static inline void revert_3switch(Graph& g, int u1, int v1, int u2, int v2, int u3, int v3,
                                  int a1, int b1, int a2, int b2, int a3, int b3) {
    g.toggle_bits(a1, b1); g.toggle_bits(a2, b2); g.toggle_bits(a3, b3);
    g.toggle_bits(u1, v1); g.toggle_bits(u2, v2); g.toggle_bits(u3, v3);
}

static inline bool try_4switch(Graph& g, int i, int j, int k, int l, std::mt19937_64& rng,
                               int& u1, int& v1, int& u2, int& v2,
                               int& u3, int& v3, int& u4, int& v4,
                               int& a1, int& b1, int& a2, int& b2,
                               int& a3, int& b3, int& a4, int& b4) {
    if (i == j || i == k || i == l || j == k || j == l || k == l) return false;
    u1 = g.edges[i].u; v1 = g.edges[i].v;
    u2 = g.edges[j].u; v2 = g.edges[j].v;
    u3 = g.edges[k].u; v3 = g.edges[k].v;
    u4 = g.edges[l].u; v4 = g.edges[l].v;
    uint64_t m = (1ULL << u1) | (1ULL << v1);
    if (m & ((1ULL << u2) | (1ULL << v2))) return false;
    m |= (1ULL << u2) | (1ULL << v2);
    if (m & ((1ULL << u3) | (1ULL << v3))) return false;
    m |= (1ULL << u3) | (1ULL << v3);
    if (m & ((1ULL << u4) | (1ULL << v4))) return false;
    if (rng() & 1ULL) std::swap(u2, v2);
    if (rng() & 1ULL) std::swap(u3, v3);
    if (rng() & 1ULL) std::swap(u4, v4);
    a1 = u1; b1 = v2;
    a2 = u2; b2 = v3;
    a3 = u3; b3 = v4;
    a4 = u4; b4 = v1;
    if (g.has_edge(a1, b1) || g.has_edge(a2, b2) ||
        g.has_edge(a3, b3) || g.has_edge(a4, b4)) return false;
    g.toggle_bits(u1, v1); g.toggle_bits(u2, v2);
    g.toggle_bits(u3, v3); g.toggle_bits(u4, v4);
    g.toggle_bits(a1, b1); g.toggle_bits(a2, b2);
    g.toggle_bits(a3, b3); g.toggle_bits(a4, b4);
    return true;
}

static uint64_t compute_far_mask(int n, const uint64_t adj[64]) {
    const uint64_t all = (1ULL << n) - 1ULL;
    uint64_t near2[64];
    for (int i = 0; i < n; ++i) near2[i] = adj[i] | gather4(adj[i], adj);
    uint64_t far_verts = 0ULL;
    for (int i = 0; i < n; ++i) {
        uint64_t far = all & ~gather4(adj[i], near2);
        if (far) far_verts |= (1ULL << i) | far;
    }
    return far_verts;
}

static inline int pick_far_edge(const Graph& g, uint64_t far_verts, std::mt19937_64& rng) {
    if (!far_verts) return static_cast<int>(rng() % g.m);
    for (int t = 0; t < 10; ++t) {
        int e = static_cast<int>(rng() % g.m);
        if (far_verts & ((1ULL << g.edges[e].u) | (1ULL << g.edges[e].v))) return e;
    }
    return static_cast<int>(rng() % g.m);
}

static int steepest_descent_2sw(Graph& g, int curW, uint64_t& evals,
                                const std::atomic<bool>& stop, double max_sec,
                                std::chrono::steady_clock::time_point t0) {
    const int n = g.n;
    const int m = g.m;
    while (!stop.load(std::memory_order_relaxed)) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (dt >= max_sec) break;
        int bestW = curW;
        int bi = -1, bj = -1, bdir = 0;
        int ba1 = 0, bb1 = 0, ba2 = 0, bb2 = 0;
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                for (int dir = 0; dir < 2; ++dir) {
                    int u1, v1, u2, v2, a1, b1, a2, b2;
                    if (!apply_2sw_dir(g, i, j, dir, u1, v1, u2, v2, a1, b1, a2, b2)) continue;
                    int nd4, np2;
                    int nw = eval_wiener(n, g.adj, nd4, np2);
                    ++evals;
                    revert_2sw(g, u1, v1, u2, v2, a1, b1, a2, b2);
                    if (nw > 0 && nw < bestW) {
                        bestW = nw;
                        bi = i; bj = j; bdir = dir;
                        ba1 = a1; bb1 = b1; ba2 = a2; bb2 = b2;
                    }
                }
            }
        }
        if (bi < 0) break;
        int u1, v1, u2, v2, a1, b1, a2, b2;
        apply_2sw_dir(g, bi, bj, bdir, u1, v1, u2, v2, a1, b1, a2, b2);
        g.edges[bi] = {std::min(ba1, bb1), std::max(ba1, bb1)};
        g.edges[bj] = {std::min(ba2, bb2), std::max(ba2, bb2)};
        curW = bestW;
    }
    return curW;
}

static bool kick_graph(Graph& g, uint64_t far_verts, int num_kicks, std::mt19937_64& rng) {
    bool moved = false;
    for (int s = 0; s < num_kicks; ++s) {
        int mv = static_cast<int>(rng() % 100);
        if (mv < 35) {
            for (int t = 0; t < 20; ++t) {
                int i = pick_far_edge(g, far_verts, rng);
                int j = static_cast<int>(rng() % g.m);
                int k = static_cast<int>(rng() % g.m);
                int l = static_cast<int>(rng() % g.m);
                int u1, v1, u2, v2, u3, v3, u4, v4, a1, b1, a2, b2, a3, b3, a4, b4;
                if (try_4switch(g, i, j, k, l, rng, u1, v1, u2, v2, u3, v3, u4, v4,
                                a1, b1, a2, b2, a3, b3, a4, b4)) {
                    g.edges[i] = {std::min(a1, b1), std::max(a1, b1)};
                    g.edges[j] = {std::min(a2, b2), std::max(a2, b2)};
                    g.edges[k] = {std::min(a3, b3), std::max(a3, b3)};
                    g.edges[l] = {std::min(a4, b4), std::max(a4, b4)};
                    moved = true;
                    break;
                }
            }
        } else if (mv < 75) {
            for (int t = 0; t < 20; ++t) {
                int i = pick_far_edge(g, far_verts, rng);
                int j = static_cast<int>(rng() % g.m);
                int k = static_cast<int>(rng() % g.m);
                int u1, v1, u2, v2, u3, v3, a1, b1, a2, b2, a3, b3;
                if (try_3switch(g, i, j, k, rng, u1, v1, u2, v2, u3, v3,
                                a1, b1, a2, b2, a3, b3)) {
                    g.edges[i] = {std::min(a1, b1), std::max(a1, b1)};
                    g.edges[j] = {std::min(a2, b2), std::max(a2, b2)};
                    g.edges[k] = {std::min(a3, b3), std::max(a3, b3)};
                    moved = true;
                    break;
                }
            }
        } else {
            for (int t = 0; t < 20; ++t) {
                int i = pick_far_edge(g, far_verts, rng);
                int j = static_cast<int>(rng() % g.m);
                if (i == j) continue;
                int u1, v1, u2, v2, a1, b1, a2, b2;
                if (apply_2sw_dir(g, i, j, static_cast<int>(rng() & 1ULL),
                                  u1, v1, u2, v2, a1, b1, a2, b2)) {
                    g.edges[i] = {std::min(a1, b1), std::max(a1, b1)};
                    g.edges[j] = {std::min(a2, b2), std::max(a2, b2)};
                    moved = true;
                    break;
                }
            }
        }
    }
    return moved;
}

static std::vector<std::string> split_csv(const std::string& s) {
    std::vector<std::string> out;
    if (s.empty() || s == "-") return out;
    std::stringstream ss(s);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        if (!tok.empty()) out.push_back(tok);
    }
    return out;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "Usage: " << argv[0]
                  << " <n> <target_W> <seconds> <out_json> [seed_csv] [threads=24]\n";
        return 2;
    }
    const int n = std::stoi(argv[1]);
    const int target_W = std::stoi(argv[2]);
    const double max_sec = std::stod(argv[3]);
    const std::string out_json = argv[4];
    const std::vector<std::string> seed_paths = (argc >= 6) ? split_csv(argv[5])
                                                            : std::vector<std::string>{};
    const int nthreads = (argc >= 7) ? std::stoi(argv[6]) : 24;
    const int B4 = compute_b4(n);

    std::vector<Graph> seeds;
    for (const auto& sp : seed_paths) {
        Graph g;
        if (load_graph_json(sp, n, g)) {
            int t = 0, p = 0;
            int w = eval_wiener(n, g.adj, t, p);
            std::cout << "[INIT] Seed " << sp << " W=" << w
                      << " delta=" << (w - B4) << " d4ex=" << t << std::endl;
            seeds.push_back(g);
        } else {
            std::cout << "[INIT] Skipped seed " << sp << std::endl;
        }
    }

    std::atomic<int> global_best_W{100000000};
    std::atomic<bool> stop{false};
    std::atomic<uint64_t> total_evals{0};
    std::atomic<uint64_t> total_minima{0};
    std::mutex mtx;
    Graph global_best_g;
    bool has_global_best = false;
    auto t0 = std::chrono::steady_clock::now();

    auto update_best = [&](const Graph& g, int w, int tid, const std::string& tag) {
        if (w <= 0) return;
        int cur = global_best_W.load(std::memory_order_relaxed);
        if (w >= cur) return;
        std::lock_guard<std::mutex> lk(mtx);
        if (w < global_best_W.load()) {
            global_best_W.store(w);
            global_best_g = g;
            has_global_best = true;
            int diam, girth, p2, d4ex, c3, c4;
            int wf = eval_metrics_full(g, diam, girth, p2, d4ex, c3, c4);
            double dt = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            std::cout << "[n=" << n << " BEST] W=" << wf << " delta=" << (wf - B4)
                      << " diam=" << diam << " g=" << girth << " c3=" << c3 << " c4=" << c4
                      << " d4ex=" << d4ex << " t=" << std::fixed << std::setprecision(2) << dt
                      << "s tid=" << tid << " (" << tag << ")" << std::endl;
            save_graph_json(out_json, g, wf, B4, wf - B4, diam, girth, p2, d4ex, c3, c4, dt, tag);
            if (wf <= target_W) stop.store(true);
        }
    };

    for (size_t i = 0; i < seeds.size(); ++i) {
        int t, p;
        int w = eval_wiener(n, seeds[i].adj, t, p);
        update_best(seeds[i], w, -1, "warm_seed");
    }

    auto make_initial = [&](int tid, std::mt19937_64& rng, Graph& g, int& W) {
        if (!seeds.empty() && (rng() % 100) < 75) {
            g = seeds[static_cast<size_t>(tid + rng()) % seeds.size()];
        } else if (rng() & 1ULL) {
            if (!seed_cycle(n, rng, g, (n % 2 == 0) && (rng() & 1ULL)))
                seed_random_4reg(n, rng, g);
        } else {
            seed_random_4reg(n, rng, g);
        }
        int t, p;
        W = eval_wiener(n, g.adj, t, p);
        if (W <= 0) {
            seed_random_4reg(n, rng, g);
            W = eval_wiener(n, g.adj, t, p);
        }
    };

    const int n_ils = (nthreads * 2) / 3;
    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x115C57001ULL + tid * 0x9E3779B97F4A7C15ULL + n * 31337ULL);
        uint64_t local_evals = 0;
        uint64_t local_minima = 0;

        if (tid < n_ils) {
            // Exhaustive 2-switch steepest descent ILS with d4-biased 3/4-switch kicks
            Graph cur, best_local;
            int curW = 1000000, bestW = 1000000;
            make_initial(tid, rng, cur, curW);
            curW = steepest_descent_2sw(cur, curW, local_evals, stop, max_sec, t0);
            best_local = cur;
            bestW = curW;
            ++local_minima;
            update_best(cur, curW, tid, "ils_init");

            int stagnation = 0;
            while (!stop.load(std::memory_order_relaxed)) {
                double dt = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t0).count();
                if (dt >= max_sec) break;

                Graph trial = best_local;
                uint64_t far_m = compute_far_mask(n, trial.adj);
                int kicks = 1 + (stagnation % 5);
                if (stagnation >= 12 && has_global_best && (rng() % 100) < 40) {
                    std::lock_guard<std::mutex> lk(mtx);
                    trial = global_best_g;
                    far_m = compute_far_mask(n, trial.adj);
                    kicks = 2 + static_cast<int>(rng() % 4);
                } else if (stagnation >= 25) {
                    make_initial(tid, rng, trial, curW);
                    far_m = compute_far_mask(n, trial.adj);
                    stagnation = 0;
                    kicks = 0;
                }
                if (kicks > 0) kick_graph(trial, far_m, kicks, rng);
                int td4, tp2;
                int tw = eval_wiener(n, trial.adj, td4, tp2);
                if (tw <= 0) { ++stagnation; continue; }
                tw = steepest_descent_2sw(trial, tw, local_evals, stop, max_sec, t0);
                ++local_minima;

                if (tw < bestW) {
                    best_local = trial;
                    bestW = tw;
                    stagnation = 0;
                    update_best(trial, tw, tid, "ils_2sd");
                } else if (tw == bestW && (rng() & 1ULL)) {
                    // Neutral plateau walk to escape basin
                    best_local = trial;
                    ++stagnation;
                } else if (tw <= bestW + 2 && (rng() % 100) < 12) {
                    // Occasional mild uphill acceptance
                    best_local = trial;
                    bestW = tw;
                    ++stagnation;
                } else {
                    ++stagnation;
                }
            }
        } else {
            // Cold-ladder Parallel Tempering: T = {0.18, 0.42, 0.85, 1.65}
            const int R = 4;
            const double T[4] = {0.18, 0.42, 0.85, 1.65};
            Graph gs[4];
            int Ws[4];
            uint64_t far_masks[4];
            for (int r = 0; r < R; ++r) {
                make_initial(tid + r, rng, gs[r], Ws[r]);
                far_masks[r] = compute_far_mask(n, gs[r].adj);
                update_best(gs[r], Ws[r], tid, "cold_pt_init");
            }
            uint64_t step = 0;
            while (!stop.load(std::memory_order_relaxed)) {
                if ((step & 8191ULL) == 0ULL) {
                    double dt = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    if (dt >= max_sec) break;
                }
                ++step;
                for (int r = 0; r < R; ++r) {
                    Graph& g = gs[r];
                    int mv = static_cast<int>(rng() % 100);
                    bool bias_far = (static_cast<int>(rng() % 100) < 50);
                    int i = bias_far ? pick_far_edge(g, far_masks[r], rng)
                                     : static_cast<int>(rng() % g.m);
                    int j = static_cast<int>(rng() % g.m);
                    if (mv < 60) {
                        if (i == j) continue;
                        int u1, v1, u2, v2, a1, b1, a2, b2;
                        if (!apply_2sw_dir(g, i, j, static_cast<int>(rng() & 1ULL),
                                          u1, v1, u2, v2, a1, b1, a2, b2)) continue;
                        int nd4, np2;
                        int nw = eval_wiener(n, g.adj, nd4, np2);
                        ++local_evals;
                        bool acc = false;
                        if (nw > 0) {
                            int dE = nw - Ws[r];
                            if (dE <= 0 ||
                                std::generate_canonical<double, 53>(rng) <
                                    std::exp(-static_cast<double>(dE) / T[r]))
                                acc = true;
                        }
                        if (acc) {
                            g.edges[i] = {std::min(a1, b1), std::max(a1, b1)};
                            g.edges[j] = {std::min(a2, b2), std::max(a2, b2)};
                            Ws[r] = nw;
                            if ((step & 15ULL) == 0ULL ||
                                nw < global_best_W.load(std::memory_order_relaxed) + 5)
                                far_masks[r] = compute_far_mask(n, g.adj);
                            if (nw < global_best_W.load(std::memory_order_relaxed))
                                update_best(g, nw, tid, "cold_pt_2sw");
                        } else {
                            revert_2sw(g, u1, v1, u2, v2, a1, b1, a2, b2);
                        }
                    } else if (mv < 88) {
                        int k = static_cast<int>(rng() % g.m);
                        int u1, v1, u2, v2, u3, v3, a1, b1, a2, b2, a3, b3;
                        if (!try_3switch(g, i, j, k, rng, u1, v1, u2, v2, u3, v3,
                                         a1, b1, a2, b2, a3, b3)) continue;
                        int nd4, np2;
                        int nw = eval_wiener(n, g.adj, nd4, np2);
                        ++local_evals;
                        bool acc = false;
                        if (nw > 0) {
                            int dE = nw - Ws[r];
                            if (dE <= 0 ||
                                std::generate_canonical<double, 53>(rng) <
                                    std::exp(-static_cast<double>(dE) / T[r]))
                                acc = true;
                        }
                        if (acc) {
                            g.edges[i] = {std::min(a1, b1), std::max(a1, b1)};
                            g.edges[j] = {std::min(a2, b2), std::max(a2, b2)};
                            g.edges[k] = {std::min(a3, b3), std::max(a3, b3)};
                            Ws[r] = nw;
                            if ((step & 15ULL) == 0ULL ||
                                nw < global_best_W.load(std::memory_order_relaxed) + 5)
                                far_masks[r] = compute_far_mask(n, g.adj);
                            if (nw < global_best_W.load(std::memory_order_relaxed))
                                update_best(g, nw, tid, "cold_pt_3sw");
                        } else {
                            revert_3switch(g, u1, v1, u2, v2, u3, v3, a1, b1, a2, b2, a3, b3);
                        }
                    } else {
                        int k = static_cast<int>(rng() % g.m);
                        int l = static_cast<int>(rng() % g.m);
                        int u1, v1, u2, v2, u3, v3, u4, v4, a1, b1, a2, b2, a3, b3, a4, b4;
                        if (!try_4switch(g, i, j, k, l, rng, u1, v1, u2, v2, u3, v3, u4, v4,
                                         a1, b1, a2, b2, a3, b3, a4, b4)) continue;
                        int nd4, np2;
                        int nw = eval_wiener(n, g.adj, nd4, np2);
                        ++local_evals;
                        bool acc = false;
                        if (nw > 0) {
                            int dE = nw - Ws[r];
                            if (dE <= 0 ||
                                std::generate_canonical<double, 53>(rng) <
                                    std::exp(-static_cast<double>(dE) / T[r]))
                                acc = true;
                        }
                        if (acc) {
                            g.edges[i] = {std::min(a1, b1), std::max(a1, b1)};
                            g.edges[j] = {std::min(a2, b2), std::max(a2, b2)};
                            g.edges[k] = {std::min(a3, b3), std::max(a3, b3)};
                            g.edges[l] = {std::min(a4, b4), std::max(a4, b4)};
                            Ws[r] = nw;
                            if ((step & 15ULL) == 0ULL ||
                                nw < global_best_W.load(std::memory_order_relaxed) + 5)
                                far_masks[r] = compute_far_mask(n, g.adj);
                            if (nw < global_best_W.load(std::memory_order_relaxed))
                                update_best(g, nw, tid, "cold_pt_4sw");
                        } else {
                            g.toggle_bits(a1, b1); g.toggle_bits(a2, b2);
                            g.toggle_bits(a3, b3); g.toggle_bits(a4, b4);
                            g.toggle_bits(u1, v1); g.toggle_bits(u2, v2);
                            g.toggle_bits(u3, v3); g.toggle_bits(u4, v4);
                        }
                    }
                }
                if ((step & 63ULL) == 0ULL) {
                    for (int r = 0; r + 1 < R; ++r) {
                        double dbeta = (1.0 / T[r]) - (1.0 / T[r + 1]);
                        double dE = static_cast<double>(Ws[r + 1] - Ws[r]);
                        if (dE <= 0.0 ||
                            std::generate_canonical<double, 53>(rng) < std::exp(-dbeta * dE)) {
                            std::swap(gs[r], gs[r + 1]);
                            std::swap(Ws[r], Ws[r + 1]);
                            std::swap(far_masks[r], far_masks[r + 1]);
                        }
                    }
                }
                if (step % 250000ULL == 0ULL) {
                    make_initial(tid, rng, gs[R - 1], Ws[R - 1]);
                    far_masks[R - 1] = compute_far_mask(n, gs[R - 1].adj);
                }
            }
        }
        total_evals.fetch_add(local_evals);
        total_minima.fetch_add(local_minima);
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < nthreads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    int bw = global_best_W.load();
    std::cout << "[ILS_W3 n=" << n << "] done in " << std::fixed << std::setprecision(2) << dt
              << "s | evals=" << total_evals.load()
              << " minima=" << total_minima.load()
              << " | B4=" << B4 << " thr=" << target_W
              << " | best W=" << bw << " delta=" << (bw - B4)
              << " | hit=" << (bw <= target_W ? "YES" : "NO") << std::endl;
    return bw <= target_W ? 0 : 1;
}
