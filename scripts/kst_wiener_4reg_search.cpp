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

struct Edge {
    int u, v;
};

struct Graph {
    int n = 0;
    uint64_t adj[64] = {};
    std::vector<Edge> edges;

    void clear(int n_) {
        n = n_;
        std::memset(adj, 0, sizeof(adj));
        edges.clear();
        edges.reserve(2 * n);
    }

    inline void add_edge(int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
        edges.push_back({std::min(u, v), std::max(u, v)});
    }

    inline bool has_edge(int u, int v) const {
        return (adj[u] & (1ULL << v)) != 0ULL;
    }

    inline void toggle_edge_bits(int u, int v) {
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }

    bool verify_simple_4reg() const {
        if (static_cast<int>(edges.size()) != 2 * n) return false;
        for (int u = 0; u < n; ++u) {
            if ((adj[u] & (1ULL << u)) != 0ULL) return false;
            if (__builtin_popcountll(adj[u]) != 4) return false;
            uint64_t m = adj[u];
            while (m) {
                int v = __builtin_ctzll(m);
                m &= (m - 1ULL);
                if (v >= n || !has_edge(v, u)) return false;
            }
        }
        return true;
    }
};

struct Metrics {
    int W = -1;
    int B4 = 0;
    int delta = 0;
    int diameter = -1;
    int girth = -1;
    int p2 = 0;
    int d4_plus_excess = 0;
    int c3_count = 0;
    int c4_count = 0;
    bool connected = false;
};

static inline int compute_b4(int n) {
    return 3 * (n * (n - 1) / 2) - 10 * n;
}

static inline int compute_non4_lb(int n) {
    if (n >= 41) return std::min(n - 20, 2 * n - 73);
    return 7;
}

static inline int eval_wiener_fast(int n, const uint64_t adj[64], int& out_d4_excess) {
    const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int total = 0;
    int d4ex = 0;
    for (int s = 0; s < n; ++s) {
        uint64_t visited = 1ULL << s;
        uint64_t frontier = visited;
        int dist = 0;
        while (frontier) {
            uint64_t next = 0ULL;
            uint64_t f = frontier;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                next |= adj[u];
            }
            next &= ~visited;
            if (!next) break;
            ++dist;
            int cnt = __builtin_popcountll(next);
            total += dist * cnt;
            if (dist >= 4) d4ex += (dist - 3) * cnt;
            visited |= next;
            frontier = next;
        }
        if (visited != full) return -1;
    }
    out_d4_excess = d4ex / 2;
    return total / 2;
}

static inline int eval_wiener_and_bad_mask(
    int n, const uint64_t adj[64], int& out_d4_excess, uint64_t& out_bad_d4_mask,
    int& out_c4_pairs) {
    const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int total = 0;
    int d4ex = 0;
    uint64_t bad = 0ULL;
    for (int s = 0; s < n; ++s) {
        uint64_t visited = 1ULL << s;
        uint64_t frontier = visited;
        int dist = 0;
        while (frontier) {
            uint64_t next = 0ULL;
            uint64_t f = frontier;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                next |= adj[u];
            }
            next &= ~visited;
            if (!next) break;
            ++dist;
            int cnt = __builtin_popcountll(next);
            total += dist * cnt;
            if (dist >= 4) {
                d4ex += (dist - 3) * cnt;
                bad |= next;
                bad |= (1ULL << s);
            }
            visited |= next;
            frontier = next;
        }
        if (visited != full) return -1;
    }
    out_d4_excess = d4ex / 2;
    out_bad_d4_mask = bad;
    out_c4_pairs = 0;
    return total / 2;
}

static inline int count_triangles(int n, const uint64_t adj[64]) {
    int sum = 0;
    for (int u = 0; u < n; ++u) {
        uint64_t nu = adj[u] & ~((1ULL << (u + 1)) - 1ULL);
        while (nu) {
            int v = __builtin_ctzll(nu);
            nu &= (nu - 1ULL);
            sum += __builtin_popcountll(adj[u] & adj[v]);
        }
    }
    return sum / 3;
}

static inline int count_c4(int n, const uint64_t adj[64]) {
    int c4_sum = 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            int cn = __builtin_popcountll(adj[u] & adj[v]);
            c4_sum += cn * (cn - 1) / 2;
        }
    }
    return c4_sum / 2;
}

static Metrics eval_full_metrics(const Graph& g) {
    Metrics m;
    const int n = g.n;
    m.B4 = compute_b4(n);
    const uint64_t full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int total = 0;
    int p2_ord = 0;
    int d4ex_ord = 0;
    int diam = 0;
    m.connected = true;

    for (int s = 0; s < n; ++s) {
        uint64_t visited = 1ULL << s;
        uint64_t frontier = visited;
        int dist = 0;
        while (frontier) {
            uint64_t next = 0ULL;
            uint64_t f = frontier;
            while (f) {
                int u = __builtin_ctzll(f);
                f &= (f - 1ULL);
                next |= g.adj[u];
            }
            next &= ~visited;
            if (!next) break;
            ++dist;
            int cnt = __builtin_popcountll(next);
            total += dist * cnt;
            if (dist == 2) p2_ord += cnt;
            if (dist >= 4) d4ex_ord += (dist - 3) * cnt;
            if (dist > diam) diam = dist;
            visited |= next;
            frontier = next;
        }
        if (visited != full) {
            m.connected = false;
            return m;
        }
    }
    m.W = total / 2;
    m.p2 = p2_ord / 2;
    m.d4_plus_excess = d4ex_ord / 2;
    m.delta = m.W - m.B4;
    m.diameter = diam;
    m.c3_count = count_triangles(n, g.adj);
    m.c4_count = count_c4(n, g.adj);

    int best_girth = n + 1;
    int dist_arr[64], par_arr[64], q[64];
    for (int s = 0; s < n; ++s) {
        for (int i = 0; i < n; ++i) {
            dist_arr[i] = -1;
            par_arr[i] = -1;
        }
        int head = 0, tail = 0;
        dist_arr[s] = 0;
        q[tail++] = s;
        while (head < tail) {
            int u = q[head++];
            if (2 * dist_arr[u] + 1 >= best_girth) continue;
            uint64_t nu = g.adj[u];
            while (nu) {
                int v = __builtin_ctzll(nu);
                nu &= (nu - 1ULL);
                if (dist_arr[v] == -1) {
                    dist_arr[v] = dist_arr[u] + 1;
                    par_arr[v] = u;
                    q[tail++] = v;
                } else if (v != par_arr[u]) {
                    int cyc = dist_arr[u] + dist_arr[v] + 1;
                    if (cyc < best_girth) best_girth = cyc;
                }
            }
        }
    }
    m.girth = (best_girth <= n) ? best_girth : -1;
    return m;
}

static Graph make_circulant(int n, int a, int b) {
    Graph g;
    g.clear(n);
    for (int u = 0; u < n; ++u) {
        int nb[4] = {(u + a) % n, (u + n - a) % n, (u + b) % n, (u + n - b) % n};
        for (int k = 0; k < 4; ++k) {
            int v = nb[k];
            if (u < v && !g.has_edge(u, v)) g.add_edge(u, v);
        }
    }
    return g;
}

static bool make_bipartite_4reg(int n, std::mt19937_64& rng, Graph& g) {
    if (n % 2 != 0 || n < 8) return false;
    int h = n / 2;
    g.clear(n);
    std::vector<int> perm(h);
    for (int i = 0; i < h; ++i) perm[i] = i;
    int added = 0;
    for (int k = 0; k < 4 && added < 4; ++k) {
        bool ok = false;
        for (int tr = 0; tr < 100; ++tr) {
            std::shuffle(perm.begin(), perm.end(), rng);
            bool dup = false;
            for (int i = 0; i < h; ++i) {
                if (g.has_edge(i, h + perm[i])) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                for (int i = 0; i < h; ++i) g.add_edge(i, h + perm[i]);
                ok = true;
                ++added;
                break;
            }
        }
        if (!ok) return false;
    }
    int d4ex = 0;
    return g.verify_simple_4reg() && eval_wiener_fast(n, g.adj, d4ex) > 0;
}

static bool make_random_lift_k5(int n, std::mt19937_64& rng, Graph& g) {
    if (n % 5 != 0 || n < 10) return false;
    int L = n / 5;
    g.clear(n);
    std::vector<int> perm(L);
    for (int i = 0; i < L; ++i) perm[i] = i;
    for (int a = 0; a < 5; ++a) {
        for (int b = a + 1; b < 5; ++b) {
            std::shuffle(perm.begin(), perm.end(), rng);
            for (int i = 0; i < L; ++i) {
                g.add_edge(a * L + i, b * L + perm[i]);
            }
        }
    }
    int d4ex = 0;
    return g.verify_simple_4reg() && eval_wiener_fast(n, g.adj, d4ex) > 0;
}

// Random voltage-like / dihedral Cayley graph for even n
static bool make_cayley_dihedral(int n, std::mt19937_64& rng, Graph& g) {
    if (n % 2 != 0 || n < 10) return false;
    int k = n / 2;
    g.clear(n);
    // Vertices: 0..k-1 (r^i), k..2k-1 (s*r^i)
    // Choose a rotation r^a (0 < a < k, a != k/2) and two reflections s*r^b, s*r^c
    std::uniform_int_distribution<int> rot(1, k - 1);
    std::uniform_int_distribution<int> ref(0, k - 1);
    for (int tr = 0; tr < 100; ++tr) {
        int a = rot(rng);
        if (2 * a == k) continue;
        int b = ref(rng);
        int c = ref(rng);
        if (b == c) continue;
        g.clear(n);
        for (int i = 0; i < k; ++i) {
            int edges_try[4][2] = {
                {i, (i + a) % k},
                {k + i, k + (i + a) % k},
                {i, k + (b - i + k) % k},
                {i, k + (c - i + k) % k}
            };
            for (int e = 0; e < 4; ++e) {
                int u = edges_try[e][0], v = edges_try[e][1];
                if (u != v && !g.has_edge(u, v)) g.add_edge(u, v);
            }
        }
        int d4ex = 0;
        if (g.verify_simple_4reg() && eval_wiener_fast(n, g.adj, d4ex) > 0) return true;
    }
    return false;
}

static bool random_4reg_graph(int n, std::mt19937_64& rng, Graph& g) {
    std::vector<int> stubs;
    stubs.reserve(4 * n);
    for (int attempt = 0; attempt < 200; ++attempt) {
        stubs.clear();
        for (int u = 0; u < n; ++u) {
            for (int k = 0; k < 4; ++k) stubs.push_back(u);
        }
        std::shuffle(stubs.begin(), stubs.end(), rng);
        g.clear(n);
        std::vector<Edge> bad;
        for (int i = 0; i < 4 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || g.has_edge(u, v)) bad.push_back({u, v});
            else g.add_edge(u, v);
        }
        int guard = 0;
        while (!bad.empty() && guard < 5000) {
            ++guard;
            Edge be = bad.back();
            if (g.edges.empty()) break;
            size_t idx = static_cast<size_t>(rng() % g.edges.size());
            Edge ge = g.edges[idx];
            int a = be.u, b = be.v, c = ge.u, d = ge.v;
            if (a != c && a != d && b != c && b != d &&
                !g.has_edge(a, c) && !g.has_edge(b, d)) {
                bad.pop_back();
                g.toggle_edge_bits(c, d);
                g.edges[idx] = {std::min(a, c), std::max(a, c)};
                g.adj[a] |= (1ULL << c);
                g.adj[c] |= (1ULL << a);
                g.add_edge(b, d);
            } else if (a != d && a != c && b != c && b != d &&
                       !g.has_edge(a, d) && !g.has_edge(b, c)) {
                bad.pop_back();
                g.toggle_edge_bits(c, d);
                g.edges[idx] = {std::min(a, d), std::max(a, d)};
                g.adj[a] |= (1ULL << d);
                g.adj[d] |= (1ULL << a);
                g.add_edge(b, c);
            }
        }
        if (bad.empty() && g.verify_simple_4reg()) {
            int d4ex = 0;
            if (eval_wiener_fast(n, g.adj, d4ex) > 0) return true;
        }
    }
    return false;
}

static bool try_extend_from_prev(const Graph& prev, std::mt19937_64& rng, Graph& g) {
    if (prev.n <= 0 || prev.n + 1 > 64) return false;
    int n = prev.n + 1;
    int w = prev.n;
    const int m = static_cast<int>(prev.edges.size());
    for (int tr = 0; tr < 100; ++tr) {
        int i1 = static_cast<int>(rng() % m);
        int i2 = static_cast<int>(rng() % m);
        if (i1 == i2) continue;
        int u = prev.edges[i1].u, v = prev.edges[i1].v;
        int x = prev.edges[i2].u, y = prev.edges[i2].v;
        if (u == x || u == y || v == x || v == y) continue;
        g.clear(n);
        for (int i = 0; i < m; ++i) {
            if (i == i1 || i == i2) continue;
            g.add_edge(prev.edges[i].u, prev.edges[i].v);
        }
        g.add_edge(w, u);
        g.add_edge(w, v);
        g.add_edge(w, x);
        g.add_edge(w, y);
        int d4ex = 0;
        if (g.verify_simple_4reg() && eval_wiener_fast(n, g.adj, d4ex) > 0) return true;
    }
    return false;
}

static void random_kick(Graph& g, int steps, std::mt19937_64& rng) {
    const int m = static_cast<int>(g.edges.size());
    int done = 0, tries = 0;
    while (done < steps && tries < steps * 20) {
        ++tries;
        int i1 = static_cast<int>(rng() % m);
        int i2 = static_cast<int>(rng() % m);
        if (i1 == i2) continue;
        int u = g.edges[i1].u, v = g.edges[i1].v;
        int x = g.edges[i2].u, y = g.edges[i2].v;
        if (u == x || u == y || v == x || v == y) continue;
        int nu = x, nv = y;
        if (rng() & 1ULL) std::swap(nu, nv);
        if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
        g.toggle_edge_bits(u, v);
        g.toggle_edge_bits(x, y);
        g.toggle_edge_bits(u, nu);
        g.toggle_edge_bits(v, nv);
        int d4ex = 0;
        if (eval_wiener_fast(g.n, g.adj, d4ex) < 0) {
            g.toggle_edge_bits(u, nu);
            g.toggle_edge_bits(v, nv);
            g.toggle_edge_bits(u, v);
            g.toggle_edge_bits(x, y);
            continue;
        }
        g.edges[i1] = {std::min(u, nu), std::max(u, nu)};
        g.edges[i2] = {std::min(v, nv), std::max(v, nv)};
        ++done;
    }
}

// Fast exact greedy 2-edge switch local search (sampled or full scan of bad vertices)
static int greedy_polish(Graph& g, int cur_W, std::mt19937_64& rng, int max_passes = 20) {
    const int m = static_cast<int>(g.edges.size());
    for (int pass = 0; pass < max_passes; ++pass) {
        bool improved = false;
        // Build shuffled edge list indices to scan
        int d4ex = 0, c4_dummy = 0;
        uint64_t bad = 0ULL;
        eval_wiener_and_bad_mask(g.n, g.adj, d4ex, bad, c4_dummy);
        if (bad == 0ULL) return cur_W;

        std::vector<int> e_bad;
        e_bad.reserve(m);
        for (int i = 0; i < m; ++i) {
            if ((bad & (1ULL << g.edges[i].u)) || (bad & (1ULL << g.edges[i].v))) {
                e_bad.push_back(i);
            }
        }
        std::shuffle(e_bad.begin(), e_bad.end(), rng);
        if (e_bad.size() > 30) e_bad.resize(30);

        int best_W = cur_W;
        int bi1 = -1, bi2 = -1, bnu = -1, bnv = -1;
        for (int i1 : e_bad) {
            int u = g.edges[i1].u, v = g.edges[i1].v;
            for (int i2 = 0; i2 < m; ++i2) {
                if (i1 == i2) continue;
                int x = g.edges[i2].u, y = g.edges[i2].v;
                if (u == x || u == y || v == x || v == y) continue;
                for (int flip = 0; flip < 2; ++flip) {
                    int nu = flip ? y : x;
                    int nv = flip ? x : y;
                    if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;
                    g.toggle_edge_bits(u, v);
                    g.toggle_edge_bits(x, y);
                    g.toggle_edge_bits(u, nu);
                    g.toggle_edge_bits(v, nv);
                    int nd4 = 0;
                    int nw = eval_wiener_fast(g.n, g.adj, nd4);
                    g.toggle_edge_bits(u, nu);
                    g.toggle_edge_bits(v, nv);
                    g.toggle_edge_bits(u, v);
                    g.toggle_edge_bits(x, y);
                    if (nw > 0 && nw < best_W) {
                        best_W = nw;
                        bi1 = i1; bi2 = i2; bnu = nu; bnv = nv;
                    }
                }
            }
            if (best_W < cur_W) break; // first improvement
        }
        if (best_W < cur_W) {
            int u = g.edges[bi1].u, v = g.edges[bi1].v;
            int x = g.edges[bi2].u, y = g.edges[bi2].v;
            g.toggle_edge_bits(u, v);
            g.toggle_edge_bits(x, y);
            g.toggle_edge_bits(u, bnu);
            g.toggle_edge_bits(v, bnv);
            g.edges[bi1] = {std::min(u, bnu), std::max(u, bnu)};
            g.edges[bi2] = {std::min(v, bnv), std::max(v, bnv)};
            cur_W = best_W;
            improved = true;
        }
        if (!improved) break;
    }
    return cur_W;
}

struct BestResult {
    int W = std::numeric_limits<int>::max();
    Metrics metrics;
    Graph g;
    std::string seed_type;
    int thread_id = -1;
    double found_sec = 0.0;
};

static std::vector<std::pair<int, int>> top_circulants(int n, int limit) {
    struct Entry { int W, a, b; };
    std::vector<Entry> list;
    int half = (n - 1) / 2;
    for (int a = 1; a <= half; ++a) {
        for (int b = a + 1; b <= half; ++b) {
            Graph g = make_circulant(n, a, b);
            if (!g.verify_simple_4reg()) continue;
            int d4ex = 0;
            int W = eval_wiener_fast(n, g.adj, d4ex);
            if (W > 0) list.push_back({W, a, b});
        }
    }
    std::sort(list.begin(), list.end(), [](const Entry& x, const Entry& y) {
        return x.W < y.W;
    });
    std::vector<std::pair<int, int>> out;
    for (int i = 0; i < std::min(limit, static_cast<int>(list.size())); ++i) {
        out.push_back({list[i].a, list[i].b});
    }
    return out;
}

static BestResult solve_order(
    int n, int threads, double time_limit_sec, int stop_delta, double polish_sec,
    uint64_t base_seed, int target_delta_stop, const Graph* prev_hit) {

    const int B4 = compute_b4(n);
    const int non4_lb = compute_non4_lb(n);
    const int eff_stop_delta = (stop_delta < 0) ? (non4_lb - 1) : stop_delta;
    const int threshold = B4 + eff_stop_delta;
    const int eff_target = (target_delta_stop < 0) ? (non4_lb - 1) : target_delta_stop;
    auto t0 = std::chrono::steady_clock::now();

    auto circs = top_circulants(n, 24);
    BestResult global_best;
    std::mutex best_mtx;
    std::atomic<bool> stop_flag{false};
    std::atomic<double> hit_time_sec{-1.0};
    std::atomic<uint64_t> total_evals{0};

    // Elite pool shared across threads for ILS/reheating
    std::vector<std::pair<int, Graph>> elite;
    std::mutex elite_mtx;

    auto submit_candidate = [&](const Graph& g, int W_cand, const std::string& st, int tid) {
        if (W_cand < global_best.W) {
            std::lock_guard<std::mutex> lk(best_mtx);
            if (W_cand < global_best.W) {
                Metrics mm = eval_full_metrics(g);
                if (mm.connected && g.verify_simple_4reg()) {
                    double now_s = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    global_best.W = mm.W;
                    global_best.metrics = mm;
                    global_best.g = g;
                    global_best.seed_type = st;
                    global_best.thread_id = tid;
                    global_best.found_sec = now_s;
                    if (mm.W <= threshold) {
                        double expected = -1.0;
                        hit_time_sec.compare_exchange_strong(expected, now_s);
                    }
                    if (mm.W <= B4 + eff_target) {
                        stop_flag.store(true, std::memory_order_relaxed);
                    }
                    std::cout << "  [n=" << n << " NEW BEST] W=" << mm.W
                              << " delta=" << mm.delta
                              << " diam=" << mm.diameter
                              << " g=" << mm.girth
                              << " c3=" << mm.c3_count
                              << " c4=" << mm.c4_count
                              << " d4ex=" << mm.d4_plus_excess
                              << " t=" << std::fixed << std::setprecision(2) << now_s
                              << "s tid=" << tid << " (" << st << ")\n" << std::flush;
                }
            }
        }
        // Occasionally add strong graphs to elite pool
        if (W_cand <= global_best.W + 14) {
            std::lock_guard<std::mutex> lk(elite_mtx);
            bool dup = false;
            for (const auto& eg : elite) {
                if (eg.first == W_cand && std::memcmp(eg.second.adj, g.adj, sizeof(g.adj)) == 0) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                elite.push_back({W_cand, g});
                std::sort(elite.begin(), elite.end(), [](const auto& a, const auto& b) {
                    return a.first < b.first;
                });
                if (elite.size() > 32) elite.pop_back();
            }
        }
    };

    for (const auto& ab : circs) {
        Graph g = make_circulant(n, ab.first, ab.second);
        int d4ex = 0;
        int w = eval_wiener_fast(n, g.adj, d4ex);
        if (w > 0) {
            submit_candidate(g, w, "circ(" + std::to_string(ab.first) + "," +
                             std::to_string(ab.second) + ")", -1);
        }
    }

    if (global_best.W <= B4 + eff_target) {
        return global_best;
    }

    auto worker = [&](int tid) {
        std::mt19937_64 rng(base_seed + static_cast<uint64_t>(n) * 1000003ULL +
                            static_cast<uint64_t>(tid) * 0x9e3779b97f4a7c15ULL);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        uint64_t local_evals = 0;

        // Per-thread specialization
        int profile = tid % 6;
        // 0: pure W low-T SA
        // 1: pure W med-T SA + greedy polish
        // 2: W + light d4ex penalty
        // 3: elite ILS (heavy kick + greedy + low-T SA)
        // 4: W + c3 penalty
        // 5: pure W ultra-low-T SA (delta <= 16 refinement)
        double T_start = (profile == 0) ? 1.5 : (profile == 1) ? 2.5 :
                         (profile == 2) ? 2.0 : (profile == 3) ? 1.2 :
                         (profile == 4) ? 2.2 : 0.9;
        double T_end = (profile == 5) ? 0.04 : 0.06;
        double pen_d4 = (profile == 2) ? 0.5 : 0.0;
        double pen_c3 = (profile == 4) ? 1.0 : 0.0;

        int restart = 0;
        while (!stop_flag.load(std::memory_order_relaxed)) {
            double elapsed = std::chrono::duration<double>(
                std::chrono::steady_clock::now() - t0).count();
            if (elapsed >= time_limit_sec) break;
            double ht = hit_time_sec.load(std::memory_order_relaxed);
            if (ht >= 0.0 && elapsed >= ht + polish_sec) break;

            Graph g;
            std::string seed_type;
            bool picked = false;

            if ((profile == 3 || profile == 5 || (restart % 3 == 2)) && !picked) {
                std::lock_guard<std::mutex> lk(elite_mtx);
                if (!elite.empty()) {
                    size_t idx = static_cast<size_t>(rng() % std::min<size_t>(elite.size(), 12));
                    g = elite[idx].second;
                    int kicks = (profile == 5) ? (2 + (restart % 3)) : (3 + (restart % 6));
                    random_kick(g, kicks, rng);
                    seed_type = "elite_kick" + std::to_string(kicks);
                    picked = true;
                }
            }
            if (!picked && prev_hit && (restart % 5 == 0)) {
                if (try_extend_from_prev(*prev_hit, rng, g)) {
                    seed_type = "ext_n" + std::to_string(prev_hit->n);
                    picked = true;
                }
            }
            if (!picked && (n % 5 == 0) && (restart % 4 == 1)) {
                if (make_random_lift_k5(n, rng, g)) {
                    seed_type = "lift_K5";
                    picked = true;
                }
            }
            if (!picked && (n % 2 == 0) && (restart % 6 == 3)) {
                if (make_cayley_dihedral(n, rng, g)) {
                    seed_type = "cayley_D" + std::to_string(n / 2);
                    picked = true;
                }
            }
            if (!picked && (n % 2 == 0) && (restart % 8 == 4)) {
                if (make_bipartite_4reg(n, rng, g)) {
                    seed_type = "bipartite_4reg";
                    picked = true;
                }
            }
            if (!picked && !circs.empty() && (restart % 2 == 0)) {
                const auto& ab = circs[(tid + restart) % circs.size()];
                g = make_circulant(n, ab.first, ab.second);
                random_kick(g, 2 + (restart % 8), rng);
                seed_type = "circ_kick";
                picked = true;
            }
            if (!picked) {
                if (!random_4reg_graph(n, rng, g)) continue;
                seed_type = "random_4reg";
            }

            int d4ex = 0;
            int cur_W = eval_wiener_fast(n, g.adj, d4ex);
            if (cur_W < 0) continue;
            int cur_c3 = (pen_c3 > 0.0) ? count_triangles(n, g.adj) : 0;
            double cur_obj = cur_W + pen_d4 * d4ex + pen_c3 * cur_c3;
            int local_best_W = cur_W;
            submit_candidate(g, cur_W, seed_type, tid);

            const int m = static_cast<int>(g.edges.size());
            const int iters = (n >= 45) ? 100000 : 60000;
            const double log_ratio = std::log(T_end / T_start);
            int since_improve = 0;

            for (int it = 0; it < iters; ++it) {
                if ((it & 1023) == 0) {
                    if (stop_flag.load(std::memory_order_relaxed)) break;
                    double el = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t0).count();
                    if (el >= time_limit_sec) break;
                    double h = hit_time_sec.load(std::memory_order_relaxed);
                    if (h >= 0.0 && el >= h + polish_sec) break;
                }

                double frac = static_cast<double>(it) / static_cast<double>(iters);
                double p_scale = (frac < 0.75) ? 1.0 : (1.0 - (frac - 0.75) / 0.25);
                double T = T_start * std::exp(log_ratio * frac);

                // 85% 2-edge switch, 15% 3-edge cycle switch
                if ((rng() % 20) >= 3) {
                    int i1 = static_cast<int>(rng() % m);
                    int i2 = static_cast<int>(rng() % m);
                    if (i1 == i2) continue;
                    int u = g.edges[i1].u, v = g.edges[i1].v;
                    int x = g.edges[i2].u, y = g.edges[i2].v;
                    if (u == x || u == y || v == x || v == y) continue;
                    int nu = x, nv = y;
                    if (rng() & 1ULL) std::swap(nu, nv);
                    if (g.has_edge(u, nu) || g.has_edge(v, nv)) continue;

                    g.toggle_edge_bits(u, v);
                    g.toggle_edge_bits(x, y);
                    g.toggle_edge_bits(u, nu);
                    g.toggle_edge_bits(v, nv);

                    int new_d4ex = 0;
                    int new_W = eval_wiener_fast(n, g.adj, new_d4ex);
                    ++local_evals;

                    bool accept = false;
                    double new_obj = 0.0;
                    int new_c3 = cur_c3;
                    if (new_W > 0) {
                        if (pen_c3 > 0.0) new_c3 = count_triangles(n, g.adj);
                        new_obj = new_W + p_scale * (pen_d4 * new_d4ex + pen_c3 * new_c3);
                        double diff = new_obj - cur_obj;
                        if (diff <= 0.0 || u01(rng) < std::exp(-diff / T)) {
                            accept = true;
                        }
                        if (new_W < local_best_W) {
                            local_best_W = new_W;
                            since_improve = 0;
                            accept = true;
                            submit_candidate(g, new_W, seed_type, tid);
                        }
                    }

                    if (accept) {
                        g.edges[i1] = {std::min(u, nu), std::max(u, nu)};
                        g.edges[i2] = {std::min(v, nv), std::max(v, nv)};
                        cur_W = new_W;
                        d4ex = new_d4ex;
                        cur_c3 = new_c3;
                        cur_obj = new_obj;
                    } else {
                        g.toggle_edge_bits(u, nu);
                        g.toggle_edge_bits(v, nv);
                        g.toggle_edge_bits(u, v);
                        g.toggle_edge_bits(x, y);
                    }
                } else {
                    // 3-edge switch: (a,b),(c,d),(e,f) -> (a,c),(d,e),(f,b)
                    int i1 = static_cast<int>(rng() % m);
                    int i2 = static_cast<int>(rng() % m);
                    int i3 = static_cast<int>(rng() % m);
                    if (i1 == i2 || i1 == i3 || i2 == i3) continue;
                    int a = g.edges[i1].u, b = g.edges[i1].v;
                    int c = g.edges[i2].u, d = g.edges[i2].v;
                    int e = g.edges[i3].u, f = g.edges[i3].v;
                    if (rng() & 1ULL) std::swap(a, b);
                    if (rng() & 1ULL) std::swap(c, d);
                    if (rng() & 1ULL) std::swap(e, f);
                    // Distinctness
                    if (a == c || a == d || a == e || a == f ||
                        b == c || b == d || b == e || b == f ||
                        c == e || c == f || d == e || d == f) continue;
                    if (g.has_edge(a, c) || g.has_edge(d, e) || g.has_edge(f, b)) continue;

                    g.toggle_edge_bits(a, b);
                    g.toggle_edge_bits(c, d);
                    g.toggle_edge_bits(e, f);
                    g.toggle_edge_bits(a, c);
                    g.toggle_edge_bits(d, e);
                    g.toggle_edge_bits(f, b);

                    int new_d4ex = 0;
                    int new_W = eval_wiener_fast(n, g.adj, new_d4ex);
                    ++local_evals;

                    bool accept = false;
                    double new_obj = 0.0;
                    int new_c3 = cur_c3;
                    if (new_W > 0) {
                        if (pen_c3 > 0.0) new_c3 = count_triangles(n, g.adj);
                        new_obj = new_W + p_scale * (pen_d4 * new_d4ex + pen_c3 * new_c3);
                        double diff = new_obj - cur_obj;
                        if (diff <= 0.0 || u01(rng) < std::exp(-diff / T)) {
                            accept = true;
                        }
                        if (new_W < local_best_W) {
                            local_best_W = new_W;
                            since_improve = 0;
                            accept = true;
                            submit_candidate(g, new_W, seed_type + "+3sw", tid);
                        }
                    }

                    if (accept) {
                        g.edges[i1] = {std::min(a, c), std::max(a, c)};
                        g.edges[i2] = {std::min(d, e), std::max(d, e)};
                        g.edges[i3] = {std::min(f, b), std::max(f, b)};
                        cur_W = new_W;
                        d4ex = new_d4ex;
                        cur_c3 = new_c3;
                        cur_obj = new_obj;
                    } else {
                        g.toggle_edge_bits(a, c);
                        g.toggle_edge_bits(d, e);
                        g.toggle_edge_bits(f, b);
                        g.toggle_edge_bits(a, b);
                        g.toggle_edge_bits(c, d);
                        g.toggle_edge_bits(e, f);
                    }
                }

                ++since_improve;
                if (since_improve == 8000 && cur_W <= global_best.W + 20) {
                    int pw = greedy_polish(g, cur_W, rng, 15);
                    if (pw < cur_W) {
                        cur_W = pw;
                        d4ex = 0;
                        eval_wiener_fast(n, g.adj, d4ex);
                        cur_c3 = (pen_c3 > 0.0) ? count_triangles(n, g.adj) : 0;
                        cur_obj = cur_W + p_scale * (pen_d4 * d4ex + pen_c3 * cur_c3);
                        if (cur_W < local_best_W) local_best_W = cur_W;
                        submit_candidate(g, cur_W, seed_type + "+greedy", tid);
                        since_improve = 0;
                    }
                }
                if (since_improve > 16000) {
                    // Restart from elite with small kick or break to fresh seed
                    break;
                }
            }

            // Final greedy polish if close to best
            if (cur_W <= global_best.W + 16 && !stop_flag.load(std::memory_order_relaxed)) {
                int pw = greedy_polish(g, cur_W, rng, 20);
                if (pw < cur_W) {
                    submit_candidate(g, pw, seed_type + "+end_greedy", tid);
                }
            }
            ++restart;
        }
        total_evals.fetch_add(local_evals, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    pool.reserve(threads);
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    double elapsed = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t0).count();
    std::cout << "[n=" << n << "] done in " << std::fixed << std::setprecision(2) << elapsed
              << "s | evals=" << total_evals.load()
              << " | B4=" << B4 << " thr=" << threshold
              << " | best W=" << global_best.W << " delta=" << global_best.metrics.delta
              << " diam=" << global_best.metrics.diameter
              << " girth=" << global_best.metrics.girth
              << " p2=" << global_best.metrics.p2
              << " c3=" << global_best.metrics.c3_count
              << " c4=" << global_best.metrics.c4_count
              << " d4ex=" << global_best.metrics.d4_plus_excess
              << " hit=" << (global_best.W <= threshold ? "YES" : "NO")
              << " (" << global_best.seed_type << ", t=" << global_best.found_sec << "s)\n"
              << std::flush;
    return global_best;
}

static void write_json(const std::string& path, const std::vector<BestResult>& results,
                       const std::string& mode, int threads) {
    std::ofstream out(path);
    out << "{\n";
    out << "  \"mode\": \"" << mode << "\",\n";
    out << "  \"threads\": " << threads << ",\n";
    out << "  \"results\": [\n";
    for (size_t i = 0; i < results.size(); ++i) {
        const auto& r = results[i];
        const auto& m = r.metrics;
        out << "    {\n";
        out << "      \"n\": " << r.g.n << ",\n";
        out << "      \"m\": " << (2 * r.g.n) << ",\n";
        const int nl = compute_non4_lb(r.g.n);
        out << "      \"B4\": " << m.B4 << ",\n";
        out << "      \"non4_lb_base\": 7,\n";
        out << "      \"non4_lb_strong\": " << nl << ",\n";
        out << "      \"threshold_base\": " << (m.B4 + 6) << ",\n";
        out << "      \"threshold_strong\": " << (m.B4 + nl - 1) << ",\n";
        out << "      \"threshold\": " << (m.B4 + nl - 1) << ",\n";
        out << "      \"W\": " << m.W << ",\n";
        out << "      \"delta\": " << m.delta << ",\n";
        out << "      \"hit_base\": " << (m.delta <= 6 ? "true" : "false") << ",\n";
        out << "      \"hit\": " << (m.delta <= nl - 1 ? "true" : "false") << ",\n";
        out << "      \"diameter\": " << m.diameter << ",\n";
        out << "      \"girth\": " << m.girth << ",\n";
        out << "      \"p2\": " << m.p2 << ",\n";
        out << "      \"d4_plus_excess\": " << m.d4_plus_excess << ",\n";
        out << "      \"c3_count\": " << m.c3_count << ",\n";
        out << "      \"c4_count\": " << m.c4_count << ",\n";
        out << "      \"seed_type\": \"" << r.seed_type << "\",\n";
        out << "      \"thread_id\": " << r.thread_id << ",\n";
        out << "      \"found_sec\": " << std::fixed << std::setprecision(4) << r.found_sec << ",\n";
        out << "      \"adj\": [\n";
        for (int u = 0; u < r.g.n; ++u) {
            out << "        [";
            uint64_t nu = r.g.adj[u];
            bool first = true;
            while (nu) {
                int v = __builtin_ctzll(nu);
                nu &= (nu - 1ULL);
                if (!first) out << ", ";
                out << v;
                first = false;
            }
            out << "]" << (u + 1 < r.g.n ? "," : "") << "\n";
        }
        out << "      ]\n";
        out << "    }" << (i + 1 < results.size() ? "," : "") << "\n";
    }
    out << "  ]\n";
    out << "}\n";
}

int main(int argc, char** argv) {
    int nmin = 43, nmax = 52;
    std::vector<int> explicit_ns;
    int threads = 24;
    double time_per_n = 120.0;
    double polish_sec = 2.0;
    int stop_delta = -1; // -1 => auto strong Moore bound non4_lb(n) - 1
    int target_delta_stop = -1; // -1 => stop as soon as non4_lb(n) - 1 is reached
    uint64_t seed = 20261225ULL;
    bool stop_on_miss = false;
    std::string mode = "sprint";
    std::string out_path = "route_c/receipts/kst_hits.json";

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&]() -> std::string {
            if (i + 1 >= argc) {
                std::cerr << "Missing value for " << a << "\n";
                std::exit(2);
            }
            return argv[++i];
        };
        if (a == "--nmin") nmin = std::stoi(need());
        else if (a == "--nmax") nmax = std::stoi(need());
        else if (a == "--ns") {
            std::stringstream ss(need());
            std::string tok;
            while (std::getline(ss, tok, ',')) {
                if (!tok.empty()) explicit_ns.push_back(std::stoi(tok));
            }
        } else if (a == "--threads") threads = std::stoi(need());
        else if (a == "--time-per-n") time_per_n = std::stod(need());
        else if (a == "--polish-sec") polish_sec = std::stod(need());
        else if (a == "--stop-delta") stop_delta = std::stoi(need());
        else if (a == "--target-delta") target_delta_stop = std::stoi(need());
        else if (a == "--seed") seed = std::stoull(need());
        else if (a == "--stop-on-miss") stop_on_miss = true;
        else if (a == "--mode") mode = need();
        else if (a == "--out") out_path = need();
        else {
            std::cerr << "Unknown arg: " << a << "\n";
            return 2;
        }
    }

    if (explicit_ns.empty()) {
        for (int n = nmin; n <= nmax; ++n) explicit_ns.push_back(n);
    }

    std::vector<BestResult> results;
    Graph prev_graph;
    bool has_prev = false;
    for (int n : explicit_ns) {
        if (n < 5 || n > 64) {
            std::cerr << "Unsupported n=" << n << "\n";
            return 2;
        }
        auto r = solve_order(n, threads, time_per_n, stop_delta, polish_sec,
                             seed, target_delta_stop, has_prev ? &prev_graph : nullptr);
        results.push_back(r);
        prev_graph = r.g;
        has_prev = true;
        write_json(out_path, results, mode, threads);
        if (stop_on_miss && r.metrics.delta > stop_delta) {
            std::cout << "[STOP-ON-MISS] stopping after n=" << n
                      << " (delta=" << r.metrics.delta << " > " << stop_delta << ")\n";
            break;
        }
    }
    return 0;
}
