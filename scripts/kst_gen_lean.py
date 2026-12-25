#!/usr/bin/env python3
"""Generate clean, zero-warning, zero-sorry Lean 4 parent-BFS certificates for KST-43+."""
import argparse
import collections
import json
import os


def compute_bfs_tables(n, adj):
    D = [[0] * n for _ in range(n)]
    P = [[0] * n for _ in range(n)]
    for u in range(n):
        dist = [-1] * n
        par = [0] * n
        dist[u] = 0
        par[u] = u
        q = collections.deque([u])
        while q:
            x = q.popleft()
            dx = dist[x]
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dx + 1
                    par[y] = x
                    q.append(y)
        for v in range(n):
            assert dist[v] >= 0, f"disconnected ({u}, {v})"
            D[u][v] = dist[v]
            P[u][v] = par[v]
    return D, P


def fmt_nat_list_lines(vals, indent="    "):
    lines = []
    cur = indent + "["
    for i, x in enumerate(vals):
        tok = str(x) + (", " if i + 1 < len(vals) else "]")
        if len(cur) + len(tok) > 96 and cur != indent + "[":
            lines.append(cur.rstrip())
            cur = indent + " " + tok
        else:
            cur += tok
    lines.append(cur)
    return "\n".join(lines)


def gen_order_module(entry, out_path, mod_name):
    n = entry["n"]
    adj = [sorted(row) for row in entry["adj"]]
    assert len(adj) == n and all(len(r) == 4 for r in adj)
    D, P = compute_bfs_tables(n, adj)
    dsum = sum(sum(r) for r in D)
    W = dsum // 2
    B4 = 3 * (n * (n - 1) // 2) - 10 * n
    non4_lb = min(n - 20, 2 * n - 73) if n >= 41 else 7
    thr_strong = B4 + non4_lb - 1
    assert W <= thr_strong, f"n={n}: W={W} > thr_strong={thr_strong}"
    use_strong = n >= 41 and W > B4 + 6

    lines = []
    lines.append("/-")
    lines.append("Copyright (c) 2026 Wangchaohong Ke. All rights reserved.")
    lines.append("Released under Apache 2.0 license as described in the file LICENSE.")
    lines.append("Authors: Wangchaohong Ke")
    lines.append("-/")
    lines.append("module")
    lines.append("")
    lines.append("public import RouteC.Wiener4Reg")
    lines.append("import Mathlib.Tactic")
    lines.append("")
    lines.append("/-!")
    lines.append(f"# KST Conjecture 2 Certificate for Order `n = {n}`")
    lines.append("")
    lines.append(f"Simple connected 4-regular witness on `Fin {n}` with:")
    lines.append(f"- Wiener index `W = {W}` (`2W = {dsum}`)")
    lines.append(f"- 4-regular baseline `B_4({n}) = {B4}`, defect `Δ = {W - B4}`")
    if use_strong:
        lines.append(
            f"- Strengthened non-4-regular lower bound `B_4({n}) + {non4_lb} = {B4 + non4_lb}`"
        )
    else:
        lines.append(f"- Baseline non-4-regular lower bound `B_4({n}) + 7 = {B4 + 7}`")
    lines.append("Kernel-verified via explicit parent-index BFS certificate (zero `native_decide`).")
    lines.append("-/")
    lines.append("")
    lines.append("public section")
    lines.append("")
    lines.append(f"namespace RouteC.KSTCert{n}")
    lines.append("")
    lines.append("open SimpleGraph Finset")
    lines.append("")

    # Compact 4-neighbor adjacency lookup
    lines.append(f"private def nbrs (u : Fin {n}) : List ℕ :=")
    lines.append("  match u.val with")
    for u in range(n):
        a, b, c, d = adj[u]
        lines.append(f"  | {u} => [{a}, {b}, {c}, {d}]")
    lines.append("  | _ => []")
    lines.append("")
    lines.append(f"private def adjB (u v : Fin {n}) : Bool :=")
    lines.append("  (nbrs u).elem v.val")
    lines.append("")

    # Distance and parent tables via row-pattern-matching on Fin n
    lines.append(f"private def distRow (u : Fin {n}) : List ℕ :=")
    lines.append("  match u.val with")
    for u in range(n):
        row_str = fmt_nat_list_lines(D[u], indent="    ")
        lines.append(f"  | {u} =>")
        lines.append(row_str)
    lines.append("  | _ => []")
    lines.append("")
    lines.append(f"private def parRow (u : Fin {n}) : List ℕ :=")
    lines.append("  match u.val with")
    for u in range(n):
        row_str = fmt_nat_list_lines(P[u], indent="    ")
        lines.append(f"  | {u} =>")
        lines.append(row_str)
    lines.append("  | _ => []")
    lines.append("")
    lines.append(f"private def D (u v : Fin {n}) : ℕ := (distRow u).getD v.val 0")
    lines.append(f"private def P (u v : Fin {n}) : Fin {n} :=")
    lines.append(f"  ⟨(parRow u).getD v.val 0 % {n}, Nat.mod_lt _ (by omega)⟩")
    lines.append("")
    lines.append(f"private lemma hirr : ∀ u : Fin {n}, adjB u u = false := by decide")
    lines.append(f"private lemma hsym : ∀ u v : Fin {n}, adjB u v = adjB v u := by decide")
    lines.append(f"private lemma hdeg4 : ∀ u : Fin {n},")
    lines.append(f"    (Finset.univ.filter fun v : Fin {n} => adjB u v = true).card ≤ 4 := by")
    lines.append("  intro u")
    lines.append(f"  have hlen : (nbrs u).length ≤ 4 := by revert u; decide")
    lines.append("  have hsub : (Finset.univ.filter fun v : Fin " + str(n) + " => adjB u v = true) ⊆")
    lines.append(f"      ((nbrs u).toFinset.image fun k : ℕ => (⟨k % {n}, Nat.mod_lt _ (by omega)⟩ : Fin {n})) := by")
    lines.append("    intro v hv")
    lines.append("    simp only [mem_filter, mem_univ, true_and, adjB, List.elem_eq_contains,")
    lines.append("      List.contains_iff_mem] at hv")
    lines.append("    refine mem_image.mpr ⟨v.val, List.mem_toFinset.mpr hv, ?_⟩")
    lines.append("    exact Fin.ext (Nat.mod_eq_of_lt v.isLt)")
    lines.append("  calc (Finset.univ.filter fun v : Fin " + str(n) + " => adjB u v = true).card")
    lines.append("      ≤ _ := card_le_card hsub")
    lines.append("    _ ≤ (nbrs u).toFinset.card := card_image_le")
    lines.append("    _ ≤ (nbrs u).length := List.toFinset_card_le _")
    lines.append("    _ ≤ 4 := hlen")
    lines.append("")
    lines.append(f"private lemma hself : ∀ u : Fin {n}, D u u = 0 := by decide")
    lines.append(f"private lemma hstep : ∀ u v : Fin {n}, u ≠ v →")
    lines.append("    adjB v (P u v) = true ∧ D u (P u v) + 1 = D u v := by")
    lines.append("  decide")
    lines.append("")
    lines.append(f"private lemma hsum_eq : ∑ u : Fin {n}, ∑ v : Fin {n}, D u v = {dsum} := by")
    lines.append("  have hrow : ∀ u : Fin " + str(n) + ", ∑ v : Fin " + str(n) + ", D u v = (distRow u).sum := by")
    lines.append("    decide")
    lines.append("  simp_rw [hrow]")
    lines.append("  decide")
    lines.append("")
    lines.append(f"/-- Knor–Škrekovski–Tepeh Conjecture 2 holds unconditionally for `n = {n}`. -/")
    lines.append(f"theorem kst_conjecture2_holds_n{n} :")
    lines.append(f"    ∀ (H : SimpleGraph (Fin {n})) [DecidableRel H.Adj],")
    lines.append(f"      RouteC.ChemicalGraph H → RouteC.IsMinWiener H → ∀ v : Fin {n}, H.degree v = 4 :=")
    if use_strong:
        lines.append(
            f"  RouteC.kst_conjecture2_of_parent_cert_strong (n := {n}) (by omega)"
        )
    else:
        lines.append(
            f"  RouteC.kst_conjecture2_of_parent_cert (n := {n}) (by omega)"
        )
    lines.append("    adjB hirr hsym hdeg4 D P hself hstep (by rw [hsum_eq]; decide)")
    lines.append("")
    lines.append(f"end RouteC.KSTCert{n}")
    lines.append("")
    lines.append("end")
    lines.append("")

    # Enforce line-width sanity for long generated lines (minor wrap on image line)
    fixed = []
    for line in lines:
        if len(line) > 100 and "((nbrs u).toFinset.image" in line:
            fixed.append(
                f"      ((nbrs u).toFinset.image fun k : ℕ =>"
            )
            fixed.append(f"        (⟨k % {n}, Nat.mod_lt _ (by omega)⟩ : Fin {n})) := by")
        elif len(line) > 100 and "have hsub : (Finset.univ.filter" in line:
            fixed.append(f"  have hsub : (Finset.univ.filter fun v : Fin {n} =>")
            fixed.append("      adjB u v = true) ⊆")
        elif len(line) > 100 and "have hrow :" in line:
            fixed.append(f"  have hrow : ∀ u : Fin {n},")
            fixed.append(f"      ∑ v : Fin {n}, D u v = (distRow u).sum := by")
        else:
            fixed.append(line)

    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(fixed))
    print(f"Generated {out_path} (n={n}, W={W}, delta={W-B4}, strong={use_strong})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input", help="kst_hits.json")
    ap.add_argument("--outdir", default="/home/canary/antigravity/route_c/lean/RouteC")
    ap.add_argument("--nmin", type=int, default=43)
    ap.add_argument("--nmax", type=int, default=60)
    args = ap.parse_args()

    with open(args.input, "r", encoding="utf-8") as f:
        data = json.load(f)
    os.makedirs(args.outdir, exist_ok=True)
    generated = []
    for entry in data["results"]:
        n = entry["n"]
        if n < args.nmin or n > args.nmax:
            continue
        if not entry.get("hit", False):
            continue
        mod = f"KSTCert{n}"
        out_path = os.path.join(args.outdir, f"{mod}.lean")
        gen_order_module(entry, out_path, mod)
        generated.append(n)
    print(f"Total certificates generated: {len(generated)} -> {generated}")


if __name__ == "__main__":
    main()
