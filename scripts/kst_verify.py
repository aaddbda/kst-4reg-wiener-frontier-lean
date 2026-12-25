#!/usr/bin/env python3
"""Independent pure-Python BFS verifier for KST-43+ 4-regular Wiener certificates."""
import argparse
import collections
import hashlib
import json
import sys


def verify_graph(entry):
    n = entry["n"]
    adj = entry["adj"]
    assert isinstance(n, int) and n >= 5, f"invalid n={n}"
    assert len(adj) == n, f"n={n}: adj len {len(adj)} != n"

    # Simplicity & 4-regularity
    adj_sets = []
    edge_count_twice = 0
    for u in range(n):
        nbrs = adj[u]
        assert len(nbrs) == 4, f"n={n}, u={u}: deg={len(nbrs)} != 4"
        s = set(nbrs)
        assert len(s) == 4, f"n={n}, u={u}: duplicate neighbor"
        assert u not in s, f"n={n}, u={u}: self-loop"
        for v in s:
            assert 0 <= v < n, f"n={n}, u={u}: out-of-range neighbor {v}"
        adj_sets.append(s)
        edge_count_twice += len(nbrs)

    for u in range(n):
        for v in adj_sets[u]:
            assert u in adj_sets[v], f"n={n}: asymmetric edge ({u}, {v})"

    m = edge_count_twice // 2
    assert m == 2 * n, f"n={n}: m={m} != 2n"

    # All-pairs BFS
    total_dist = 0
    p2_twice = 0
    d4_excess_twice = 0
    diameter = 0
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            du = dist[u]
            for v in adj_sets[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    q.append(v)
        for v in range(n):
            dv = dist[v]
            assert dv >= 0, f"n={n}: disconnected ({s}, {v})"
            total_dist += dv
            if dv == 2:
                p2_twice += 1
            if dv >= 4:
                d4_excess_twice += dv - 3
            if dv > diameter:
                diameter = dv

    W = total_dist // 2
    assert total_dist % 2 == 0
    p2 = p2_twice // 2
    d4_excess = d4_excess_twice // 2
    B4 = 3 * (n * (n - 1) // 2) - 10 * n
    non4_lb = min(n - 20, 2 * n - 73) if n >= 41 else 7
    thr_base = B4 + 6
    thr_strong = B4 + non4_lb - 1
    delta = W - B4
    assert delta == (6 * n - p2) + d4_excess, f"n={n}: identity mismatch"

    # Exact girth
    girth = n + 1
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= girth:
                continue
            for v in adj_sets[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif v != par[u]:
                    cyc = dist[u] + dist[v] + 1
                    if cyc < girth:
                        girth = cyc
    if girth > n:
        girth = -1

    # Compare with reported values
    assert entry["W"] == W, f"n={n}: reported W={entry['W']} != {W}"
    assert entry["B4"] == B4, f"n={n}: reported B4={entry['B4']} != {B4}"
    assert entry["delta"] == delta, f"n={n}: reported delta={entry['delta']} != {delta}"
    assert entry["p2"] == p2, f"n={n}: reported p2={entry['p2']} != {p2}"
    assert entry["diameter"] == diameter, f"n={n}: reported diam={entry['diameter']} != {diameter}"
    assert entry["girth"] == girth, f"n={n}: reported girth={entry['girth']} != {girth}"
    assert entry["d4_plus_excess"] == d4_excess, (
        f"n={n}: reported d4ex={entry['d4_plus_excess']} != {d4_excess}"
    )

    return {
        "n": n,
        "m": m,
        "B4": B4,
        "non4_lb": non4_lb,
        "threshold_base": thr_base,
        "threshold_strong": thr_strong,
        "W": W,
        "delta": delta,
        "hit_base": delta <= 6,
        "hit": W <= thr_strong,
        "diameter": diameter,
        "girth": girth,
        "p2": p2,
        "d4_plus_excess": d4_excess,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input", help="Path to kst_hits.json")
    ap.add_argument("--log", default=None, help="Optional log output path")
    args = ap.parse_args()

    with open(args.input, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    data = json.loads(raw.decode("utf-8"))

    lines = []
    lines.append("KST Independent Pure-Python BFS Verification (with Strengthened Moore LB)")
    lines.append(f"Input: {args.input}")
    lines.append(f"SHA256: {sha}")
    lines.append(f"Entries: {len(data['results'])}")
    lines.append("-" * 98)
    lines.append(
        f"{'n':>4} {'m':>4} {'B4':>6} {'lb_s':>5} {'thr_s':>6} {'W':>6} {'delta':>6} "
        f"{'diam':>5} {'girth':>5} {'p2':>5} {'d4ex':>5} {'status':>8}"
    )

    all_ok = True
    hits = 0
    hits_base = 0
    for entry in data["results"]:
        res = verify_graph(entry)
        status = "HIT" if res["hit"] else "MISS"
        if res["hit"]:
            hits += 1
        else:
            all_ok = False
        if res["hit_base"]:
            hits_base += 1
        lines.append(
            f"{res['n']:>4} {res['m']:>4} {res['B4']:>6} {res['non4_lb']:>5} "
            f"{res['threshold_strong']:>6} {res['W']:>6} {res['delta']:>6} "
            f"{res['diameter']:>5} {res['girth']:>5} {res['p2']:>5} "
            f"{res['d4_plus_excess']:>5} {status:>8}"
        )

    lines.append("-" * 98)
    lines.append(
        f"Summary: {hits}/{len(data['results'])} orders beat B4(n) + min(n-20, 2n-73) "
        f"({hits_base} also beat baseline B4(n) + 7); all graphs simple, connected, 4-regular."
    )
    out_text = "\n".join(lines) + "\n"
    print(out_text, end="")
    if args.log:
        with open(args.log, "w", encoding="utf-8") as f:
            f.write(out_text)
    if not all_ok and data.get("mode") == "regression":
        sys.exit(1)


if __name__ == "__main__":
    main()
