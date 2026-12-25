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


static inline uint64_t get_bad_vertices(const Graph& g) {
    const int n = g.n;
    const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    uint64_t bad = 0ULL;
    for (int s = 0; s < n; ++s) {
        uint64_t vis = 1ULL << s;
        uint64_t n1 = g.adj[s];
        vis |= n1;
        uint64_t n2 = 0ULL;
        for (uint64_t f = n1; f; f &= (f - 1ULL)) n2 |= g.adj[__builtin_ctzll(f)];
        n2 &= ~vis;
        vis |= n2;
        uint64_t n3 = 0ULL;
        for (uint64_t f = n2; f; f &= (f - 1ULL)) n3 |= g.adj[__builtin_ctzll(f)];
        n3 &= ~vis;
        vis |= n3;
        if (vis != full) {
            bad |= (1ULL << s);
            bad |= (full & ~vis);
        }
    }
    return bad;
}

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

static bool load_graph_from_json(const std::string& path, int expected_n, Graph& g) {
    std::ifstream ifs(path);
    if (!ifs) return false;
    std::string s((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    auto pos = s.find("\"adj\"");
    if (pos == std::string::npos) return false;
    pos = s.find('[', pos);
    if (pos == std::string::npos) return false;
    g.clear(expected_n);
    int u = 0;
    size_t i = pos + 1;
    while (i < s.size() && u < expected_n) {
        if (s[i] == ']') break;
        if (s[i] == '[') {
            ++i;
            while (i < s.size() && s[i] != ']') {
                if (s[i] >= '0' && s[i] <= '9') {
                    int v = 0;
                    while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
                        v = v * 10 + (s[i] - '0');
                        ++i;
                    }
                    if (u < v && v < expected_n) g.add_edge(u, v);
                } else {
                    ++i;
                }
            }
            ++u;
            if (i < s.size() && s[i] == ']') ++i;
        } else {
            ++i;
        }
    }
    int d4, p2;
    return u == expected_n && g.verify_simple_4reg() && eval_wiener(expected_n, g.adj, d4, p2) > 0;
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

static bool extend_4reg_plus1(const Graph& base, std::mt19937_64& rng, Graph& g) {
    int n = base.n + 1;
    if (n > 64) return false;
    for (int att = 0; att < 100; ++att) {
        int i1 = static_cast<int>(rng() % base.m);
        int i2 = static_cast<int>(rng() % base.m);
        if (i1 == i2) continue;
        int u = base.edges[i1].u, v = base.edges[i1].v;
        int x = base.edges[i2].u, y = base.edges[i2].v;
        if (u == x || u == y || v == x || v == y) continue;
        g.clear(n);
        for (int i = 0; i < base.m; ++i) {
            if (i == i1 || i == i2) continue;
            g.add_edge(base.edges[i].u, base.edges[i].v);
        }
        int w = base.n;
        g.add_edge(u, w); g.add_edge(v, w); g.add_edge(x, w); g.add_edge(y, w);
        int d4, p2;
        if (g.verify_simple_4reg() && eval_wiener(n, g.adj, d4, p2) > 0) return true;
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

static inline bool apply_random_2switch(Graph& g, std::mt19937_64& rng,
                                        const std::vector<int>& bias_edges) {
    for (int att = 0; att < 12; ++att) {
        int i1 = (!bias_edges.empty() && (rng() % 100) < 70)
                 ? bias_edges[rng() % bias_edges.size()]
                 : static_cast<int>(rng() % g.m);
        int i2 = static_cast<int>(rng() % g.m);
        if (i1 == i2) continue;
        int u = g.edges[i1].u, v = g.edges[i1].v;
        int x = g.edges[i2].u, y = g.edges[i2].v;
        if (u == x || u == y || v == x || v == y) continue;
        int nu = (rng() & 1ULL) ? y : x;
        int nv = (nu == x) ? y : x;
        if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
        g.toggle_bits(u, v); g.toggle_bits(x, y);
        g.toggle_bits(u, nu); g.toggle_bits(v, nv);
        int d4, p2;
        if (eval_wiener(g.n, g.adj, d4, p2) > 0) {
            g.edges[i1] = {std::min(u, nu), std::max(u, nu)};
            g.edges[i2] = {std::min(v, nv), std::max(v, nv)};
            return true;
        }
        g.toggle_bits(u, nu); g.toggle_bits(v, nv);
        g.toggle_bits(u, v); g.toggle_bits(x, y);
    }
    return false;
}

static int exact_2opt_descent(Graph& g, int cur_W, bool allow_sideways, uint64_t& evals,
                              std::atomic<bool>& stop_flag) {
    int sideways_left = allow_sideways ? 20 : 0;
    while (!stop_flag.load(std::memory_order_relaxed)) {
        int best_W = cur_W;
        int bi1 = -1, bi2 = -1, bnu = -1, bnv = -1;
        for (int i1 = 0; i1 < g.m; ++i1) {
            int u = g.edges[i1].u, v = g.edges[i1].v;
            for (int i2 = i1 + 1; i2 < g.m; ++i2) {
                int x = g.edges[i2].u, y = g.edges[i2].v;
                if (u == x || u == y || v == x || v == y) continue;
                for (int mode = 0; mode < 2; ++mode) {
                    int nu = (mode == 0) ? x : y;
                    int nv = (mode == 0) ? y : x;
                    if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
                    g.toggle_bits(u, v); g.toggle_bits(x, y);
                    g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                    int nd4, np2;
                    int nw = eval_wiener(g.n, g.adj, nd4, np2);
                    ++evals;
                    g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                    g.toggle_bits(u, v); g.toggle_bits(x, y);
                    if (nw > 0 && nw < best_W) {
                        best_W = nw; bi1 = i1; bi2 = i2; bnu = nu; bnv = nv;
                    }
                }
            }
        }
        if (bi1 >= 0) {
            int u = g.edges[bi1].u, v = g.edges[bi1].v;
            int x = g.edges[bi2].u, y = g.edges[bi2].v;
            g.toggle_bits(u, v); g.toggle_bits(x, y);
            g.toggle_bits(u, bnu); g.toggle_bits(v, bnv);
            g.edges[bi1] = {std::min(u, bnu), std::max(u, bnu)};
            g.edges[bi2] = {std::min(v, bnv), std::max(v, bnv)};
            cur_W = best_W;
            continue;
        }
        if (sideways_left > 0) {
            // Try a single random sideways 2-switch
            bool moved = false;
            for (int i1 = 0; i1 < g.m && !moved; ++i1) {
                int u = g.edges[i1].u, v = g.edges[i1].v;
                for (int i2 = i1 + 1; i2 < g.m && !moved; ++i2) {
                    int x = g.edges[i2].u, y = g.edges[i2].v;
                    if (u == x || u == y || v == x || v == y) continue;
                    for (int mode = 0; mode < 2 && !moved; ++mode) {
                        int nu = (mode == 0) ? x : y;
                        int nv = (mode == 0) ? y : x;
                        if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
                        g.toggle_bits(u, v); g.toggle_bits(x, y);
                        g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                        int nd4, np2;
                        int nw = eval_wiener(g.n, g.adj, nd4, np2);
                        ++evals;
                        if (nw == cur_W) {
                            g.edges[i1] = {std::min(u, nu), std::max(u, nu)};
                            g.edges[i2] = {std::min(v, nv), std::max(v, nv)};
                            moved = true;
                            --sideways_left;
                        } else {
                            g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                            g.toggle_bits(u, v); g.toggle_bits(x, y);
                        }
                    }
                }
            }
            if (moved) continue;
        }
        break;
    }
    return cur_W;
}

static bool try_focused_3switch_improve(Graph& g, int& cur_W, std::mt19937_64& rng,
                                        int samples, uint64_t& evals) {
    uint64_t bad = get_bad_vertices(g);
    std::vector<int> bad_e;
    for (int i = 0; i < g.m; ++i) {
        if (bad & ((1ULL << g.edges[i].u) | (1ULL << g.edges[i].v))) bad_e.push_back(i);
    }
    for (int s = 0; s < samples; ++s) {
        int i1 = (!bad_e.empty()) ? bad_e[rng() % bad_e.size()] : static_cast<int>(rng() % g.m);
        int i2 = static_cast<int>(rng() % g.m);
        int i3 = static_cast<int>(rng() % g.m);
        if (i1 == i2 || i1 == i3 || i2 == i3) continue;
        int a1 = g.edges[i1].u, b1 = g.edges[i1].v;
        int a2 = g.edges[i2].u, b2 = g.edges[i2].v;
        int a3 = g.edges[i3].u, b3 = g.edges[i3].v;
        if (a1 == a2 || a1 == b2 || a1 == a3 || a1 == b3 ||
            b1 == a2 || b1 == b2 || b1 == a3 || b1 == b3 ||
            a2 == a3 || a2 == b3 || b2 == a3 || b2 == b3) continue;
        if (rng() & 1ULL) std::swap(a2, b2);
        if (rng() & 1ULL) std::swap(a3, b3);
        // Replace (a1,b1),(a2,b2),(a3,b3) with (a1,b2),(a2,b3),(a3,b1)
        if (g.has_edge(a1, b2) || g.has_edge(a2, b3) || g.has_edge(a3, b1)) continue;
        g.toggle_bits(a1, b1); g.toggle_bits(a2, b2); g.toggle_bits(a3, b3);
        g.toggle_bits(a1, b2); g.toggle_bits(a2, b3); g.toggle_bits(a3, b1);
        int nd4, np2;
        int nw = eval_wiener(g.n, g.adj, nd4, np2);
        ++evals;
        if (nw > 0 && nw < cur_W) {
            g.edges[i1] = {std::min(a1, b2), std::max(a1, b2)};
            g.edges[i2] = {std::min(a2, b3), std::max(a2, b3)};
            g.edges[i3] = {std::min(a3, b1), std::max(a3, b1)};
            cur_W = nw;
            return true;
        }
        g.toggle_bits(a1, b2); g.toggle_bits(a2, b3); g.toggle_bits(a3, b1);
        g.toggle_bits(a1, b1); g.toggle_bits(a2, b2); g.toggle_bits(a3, b3);
    }
    return false;
}

static void save_graph_json(const std::string& path, const Graph& g, int W, int B4, int delta,
                            int diam, int girth, int p2, int d4ex, int c3, int c4,
                            double sec, const std::string& note) {
    std::ofstream ofs(path);
    ofs << "{\n";
    ofs << "  \"n\": " << g.n << ", \"m\": " << g.m << ", \"B4\": " << B4
        << ", \"W\": " << W << ", \"delta\": " << delta
        << ", \"diameter\": " << diam << ", \"girth\": " << girth
        << ", \"p2\": " << p2 << ", \"d4_plus_excess\": " << d4ex
        << ", \"c3_count\": " << c3 << ", \"c4_count\": " << c4
        << ", \"found_sec\": " << std::fixed << std::setprecision(4) << sec
        << ", \"note\": \"" << note << "\",\n";
    ofs << "  \"adj\": [\n";
    for (int u = 0; u < g.n; ++u) {
        ofs << "    [";
        bool first = true;
        for (uint64_t mask = g.adj[u]; mask; mask &= (mask - 1ULL)) {
            if (!first) ofs << ", ";
            ofs << __builtin_ctzll(mask);
            first = false;
        }
        ofs << "]" << (u + 1 < g.n ? "," : "") << "\n";
    }
    ofs << "  ]\n}\n";
}

int main(int argc, char** argv) {
    int n = 45;
    int threads = 24;
    double time_limit = 180.0;
    int target_delta = 16;
    uint64_t seed = 20261225ULL;
    std::string init_json = "";
    std::string extend_json = "";
    std::string out_path = "receipts/kst_ils_n45.json";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) n = std::stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--sec" && i + 1 < argc) time_limit = std::stod(argv[++i]);
        else if (a == "--target-delta" && i + 1 < argc) target_delta = std::stoi(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::stoull(argv[++i]);
        else if (a == "--init-json" && i + 1 < argc) init_json = argv[++i];
        else if (a == "--extend-json" && i + 1 < argc) extend_json = argv[++i];
        else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
    }

    if(n<12 || n>60 || threads<1 || time_limit<=0) return 2;
    const int B4 = compute_b4(n);
    auto t0 = std::chrono::steady_clock::now();

    std::atomic<bool> stop_flag{false};
    std::atomic<int> global_best_W{std::numeric_limits<int>::max()};
    std::atomic<uint64_t> total_evals{0};
    std::mutex elite_mtx;
    std::vector<std::pair<int, Graph>> elite;
    static constexpr size_t MAX_ELITE = 16;

    Graph init_g, ext_base;
    bool has_init = !init_json.empty() && load_graph_from_json(init_json, n, init_g);
    bool has_ext = !extend_json.empty() && load_graph_from_json(extend_json, n - 1, ext_base);

    Graph K5; K5.clear(5);
    for (int i = 0; i < 5; ++i) for (int j = i + 1; j < 5; ++j) K5.add_edge(i, j);

    auto submit_graph = [&](const Graph& g, int w, int tid, const std::string& note) {
        std::lock_guard<std::mutex> lk(elite_mtx);
        // Add to elite if distinct and good
        bool dup = false;
        for (const auto& eg : elite) {
            if (eg.first == w && std::memcmp(eg.second.adj, g.adj, sizeof(g.adj)) == 0) {
                dup = true; break;
            }
        }
        if (!dup && (elite.size() < MAX_ELITE || w < elite.back().first)) {
            elite.push_back({w, g});
            std::sort(elite.begin(), elite.end(),
                      [](const auto& a, const auto& b) { return a.first < b.first; });
            if (elite.size() > MAX_ELITE) elite.pop_back();
        }
        if (w < global_best_W.load(std::memory_order_relaxed)) {
            int diam, girth, p2, d4ex, c3, c4;
            int vw = eval_metrics_full(g, diam, girth, p2, d4ex, c3, c4);
            if (vw > 0 && g.verify_simple_4reg() && vw < global_best_W.load()) {
                global_best_W.store(vw);
                double sec = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t0).count();
                int del = vw - B4;
                std::cout << "[ILS n=" << n << " BEST] W=" << vw << " delta=" << del
                          << " diam=" << diam << " g=" << girth
                          << " c3=" << c3 << " c4=" << c4 << " d4ex=" << d4ex
                          << " t=" << std::fixed << std::setprecision(2) << sec
                          << "s tid=" << tid << " (" << note << ")\n" << std::flush;
                save_graph_json(out_path, g, vw, B4, del, diam, girth, p2, d4ex, c3, c4, sec, note);
                if (del <= target_delta) stop_flag.store(true, std::memory_order_relaxed);
            }
        }
    };

    if (has_init) {
        int d4, p2;
        int w0 = eval_wiener(n, init_g.adj, d4, p2);
        submit_graph(init_g, w0, -1, "warm_init");
    }

    auto worker = [&](int tid) {
        std::mt19937_64 rng(seed + static_cast<uint64_t>(n) * 1000003ULL +
                            static_cast<uint64_t>(tid) * 0x9e3779b97f4a7c15ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        uint64_t levals = 0;
        int iter = 0;

        while (!stop_flag.load(std::memory_order_relaxed)) {
            double el = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (el >= time_limit) break;

            Graph g;
            int cur_W = -1;
            std::string src = "rand";
            bool use_elite = false;
            {
                std::lock_guard<std::mutex> lk(elite_mtx);
                if (!elite.empty() && (iter > 0 || has_init) && (rng() % 100) < 65) {
                    size_t idx = rng() % elite.size();
                    g = elite[idx].second;
                    cur_W = elite[idx].first;
                    use_elite = true;
                    src = "elite";
                }
            }
            if (!use_elite) {
                bool ok = false;
                if (rng()%4==0) {
                    ok=seed_cycle(n,rng,g,n%2==0 && (rng()&1)); src="cycle";
                } else if (has_ext && (tid % 2 == 0)) {
                    ok = extend_4reg_plus1(ext_base, rng, g);
                    src = "ext";
                } else if (n % 5 == 0 && (tid % 4 == 1)) {
                    ok = random_lift_from(K5, n / 5, rng, g);
                    src = "liftK5";
                }
                if (!ok) ok = random_4reg(n, rng, g);
                if (!ok) continue;
                int d4, p2;
                cur_W = eval_wiener(n, g.adj, d4, p2);
            }

            if (use_elite) {
                // Focused ILS kick: k random (far-pair-biased) 2-switches
                uint64_t bad = get_bad_vertices(g);
                std::vector<int> bad_e;
                for (int i = 0; i < g.m; ++i) {
                    if (bad & ((1ULL << g.edges[i].u) | (1ULL << g.edges[i].v))) bad_e.push_back(i);
                }
                int k = 3 + static_cast<int>(rng() % 4); // 3..6 switches
                for (int s = 0; s < k; ++s) apply_random_2switch(g, rng, bad_e);
                int d4, p2;
                cur_W = eval_wiener(n, g.adj, d4, p2);
            }

            // Short focused SA phase (with occasional Tabu/greedy drift)
            double T_start = (tid % 3 == 0) ? 1.8 : ((tid % 3 == 1) ? 1.1 : 0.7);
            double T_end = 0.22;
            int sa_steps = use_elite ? 80000 : 120000;
            std::vector<int> bad_e;
            for (int step = 0; step < sa_steps; ++step) {
                if ((step & 2047) == 0) {
                    if (stop_flag.load(std::memory_order_relaxed)) break;
                    double e2 = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    if (e2 >= time_limit) break;
                    if (cur_W <= B4 + 35) {
                        uint64_t bad = get_bad_vertices(g);
                        bad_e.clear();
                        for (int i = 0; i < g.m; ++i) {
                            if (bad & ((1ULL << g.edges[i].u) | (1ULL << g.edges[i].v)))
                                bad_e.push_back(i);
                        }
                    } else {
                        bad_e.clear();
                    }
                }
                double frac = static_cast<double>(step) / sa_steps;
                double T = T_start * std::pow(T_end / T_start, frac);
                int i1 = (!bad_e.empty() && (rng() % 100) < 40)
                         ? bad_e[rng() % bad_e.size()]
                         : static_cast<int>(rng() % g.m);
                int i2 = static_cast<int>(rng() % g.m);
                if (i1 == i2) continue;
                int u = g.edges[i1].u, v = g.edges[i1].v;
                int x = g.edges[i2].u, y = g.edges[i2].v;
                if (u == x || u == y || v == x || v == y) continue;
                int nu = (rng() & 1ULL) ? y : x;
                int nv = (nu == x) ? y : x;
                if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
                g.toggle_bits(u, v); g.toggle_bits(x, y);
                g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                int nd4, np2;
                int nw = eval_wiener(n, g.adj, nd4, np2);
                ++levals;
                if (nw > 0) {
                    int dW = nw - cur_W;
                    if (dW <= 0 || u01(rng) < std::exp(-static_cast<double>(dW) / T)) {
                        g.edges[i1] = {std::min(u, nu), std::max(u, nu)};
                        g.edges[i2] = {std::min(v, nv), std::max(v, nv)};
                        cur_W = nw;
                        continue;
                    }
                }
                g.toggle_bits(u, nu); g.toggle_bits(v, nv);
                g.toggle_bits(u, v); g.toggle_bits(x, y);
            }

            // Polish with exact 2-opt steepest descent + focused 3-edge switches
            cur_W = exact_2opt_descent(g, cur_W, false, levals, stop_flag);
            while (cur_W <= B4 + target_delta + 12 &&
                   !stop_flag.load(std::memory_order_relaxed) &&
                   try_focused_3switch_improve(g, cur_W, rng, 20000, levals)) {
                cur_W = exact_2opt_descent(g, cur_W, false, levals, stop_flag);
            }
            submit_graph(g, cur_W, tid, src + "+2opt+3sw");
            ++iter;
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
    std::cout << "[ILS n=" << n << "] done in " << std::fixed << std::setprecision(2) << elapsed
              << "s | evals=" << total_evals.load()
              << " | B4=" << B4 << " target_W=" << (B4 + target_delta)
              << " | best W=" << bw << " delta=" << (bw - B4)
              << " | hit=" << (bw <= B4 + target_delta ? "YES" : "NO") << "\n";
    return (bw <= B4 + target_delta) ? 0 : 1;
}
