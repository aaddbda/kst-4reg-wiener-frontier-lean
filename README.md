# KST 4-Regular Chemical Graph Wiener-Index Frontier (`n = 43, 44`)

- **Author**: Wangchaohong Ke (`kewangchaohong@gmail.com`)
- **Affiliation**: East China University of Science and Technology, Shanghai, China
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Repository**: https://github.com/aaddbda/kst-4reg-wiener-frontier-lean
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621232.svg)](https://doi.org/10.5281/zenodo.25621232) (Concept DOI: `10.5281/zenodo.25621232`; `v1.0.0` Version DOI: `10.5281/zenodo.25621233`)
- **Date**: December 25, 2026

## Main Results

We extend the rigorously proved frontier of Knor–Škrekovski–Tepeh Conjecture 2
(every connected minimum-Wiener chemical graph of order $n \ge 5$ is $4$-regular)
from $n = 42$ to **$n = 43$ and $n = 44$**:

1. **Strengthened Moore Lower Bounds (`KSTFrontier/Wiener4Reg.lean`)**:
   - Baseline ($n \ge 8$): $W(G) \ge B_4(n) + 7$.
   - Radius-3 Moore bound ($n \ge 41$): $W(G) \ge B_4(n) + \min(n - 20, 2n - 73)$.
   - Neighbor-ball bound ($n \ge 50$): $W(G) \ge B_4(n) + \min(2n - 65, 5n - 223, 4n - 150)$,
     via $|B_3(w)| \le 49$ (adjacent to degree $\le 3$), $\le 45$ (adjacent to degree $\le 2$),
     and $\le 36$ (adjacent degree-3 vertices).
2. **Kernel-Verified 4-Regular Witnesses (zero `native_decide`)**:
   - $n = 43$: $W = 2286 \le 2291$ ($\Delta = 7$, diam $4$, girth $5$) — `KSTCert43.lean`
   - $n = 44$: $W = 2412 \le 2412$ ($\Delta = 14$, diam $4$, girth $5$) — `KSTCert44.lean`
   - $n = 45$: best found $W = 2540$ vs threshold $2536$ (open stop-loss, `receipts/kst_pt_n45.json`).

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
