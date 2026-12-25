# KST 4-Regular Chemical Graph Wiener-Index Frontier (`n = 43, 44, 45, 46`)

- **Author**: Wangchaohong Ke (`kewangchaohong@gmail.com`)
- **Affiliation**: East China University of Science and Technology, Shanghai, China
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Repository**: https://github.com/aaddbda/kst-4reg-wiener-frontier-lean
- **Version**: `v3.0.0`
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621232.svg)](https://doi.org/10.5281/zenodo.25621232) (Concept DOI: `10.5281/zenodo.25621232`; `v1.0.0` Version DOI: `10.5281/zenodo.25621233`)
- **Date**: December 25, 2026

## Main Results (`v3.0.0` — 33/33 Standard-Axiom Declarations)

We extend the rigorously proved frontier of Knor–Škrekovski–Tepeh Conjecture 2
(every connected minimum-Wiener chemical graph of order $n \ge 5$ is $4$-regular)
from $n = 42$ to **$n = 43, 44, 45, 46$**, and strengthen the minimizer-specific
lower bound for all $n \ge 49$:

1. **Strengthened Moore & Minimizer Lower Bounds (`KSTFrontier/Wiener4Reg.lean`)**:
   - Baseline ($n \ge 8$): $W(G) \ge B_4(n) + 7$.
   - Radius-3 Moore bound ($n \ge 41$): $W(G) \ge B_4(n) + \min(n - 20, 2n - 73)$.
   - Unconditional neighbor-ball bound ($n \ge 50$): $W(G) \ge B_4(n) + \min(2n - 65, 5n - 223, 4n - 150)$.
   - **Minimizer-specific bound (`v3.0.0`, `minDefectV3`, `non_4reg_min_wiener_lb_v3`)**:
     applies **only** to putative non-4-regular minimizers (`IsMinWiener G`), giving
     $W(G) \ge B_4(n) + 2n - 65$ ($43 \le n \le 45$),
     $W(G) \ge B_4(n) + 2n - 64$ ($46 \le n \le 48$), and
     $W(G) \ge B_4(n) + \min(2n - 48, 3n - 110)$ ($n \ge 49$).
     This raises the defect floor at $n = 49$ from $34$ to **`37`** (`thr = 3074`, gap `4`)
     and at $n = 50$ from $36$ to **`40`** (`thr = 3214`, gap `21`).
   - New helper lemmas: `card_ball3_adj_deg1_le` ($\le 41$),
     `card_ball3_deg3_adj_deg3_triangle_le` ($\le 28$),
     `card_ball3_adj_deg3_adj_deg3_le` ($\le 48$),
     `deficient_clique_no_four_deg3`, and `kst_conjecture2_of_parent_cert_v3`.
2. **Kernel-Verified 4-Regular Witnesses (zero `native_decide`)**:
   - $n = 43$: $W = 2286 \le 2291$ ($\Delta = 7$, diam $4$, girth $5$) — `KSTCert43.lean`
   - $n = 44$: $W = 2412 \le 2412$ ($\Delta = 14$, diam $4$, girth $5$) — `KSTCert44.lean`
   - $n = 45$: $W = 2540 < 2545$ ($\Delta = 20$, diam $4$, girth $5$) — `KSTCert45.lean`
   - $n = 46$: $W = 2672 < 2673$ ($\Delta = 27$, diam $4$, girth $5$) — `KSTCert46.lean`
   - Open frontier snapshot (`n = 47..60`): `receipts/kst_hits_45_60.json` ($n = 47$ gap `3`, $n = 49$ gap **`4`** under `minDefectV3`; over $8.2 \times 10^9$ Wave 3 C++17 PT/ILS evaluations archived in `receipts/wave3_*.log` and `receipts/ils_wave3_*.log`).

## Reproduction

```bash
sha256sum -c SHA256SUMS.txt
lake build
lake env lean verify_axioms.lean
python3 scripts/kst_verify.py receipts/kst_hits.json
cd paper && tectonic -X compile kst_4reg_frontier.tex --keep-logs
```

## License

Apache-2.0. See `LICENSE`.
