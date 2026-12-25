# KST 4-Regular Chemical Graph Wiener-Index Frontier (`n = 43, 44, 45, 46`)

- **Author**: Wangchaohong Ke (`kewangchaohong@gmail.com`)
- **Affiliation**: East China University of Science and Technology, Shanghai, China
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Repository**: https://github.com/aaddbda/kst-4reg-wiener-frontier-lean
- **Version**: `v2.0.0`
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25621232.svg)](https://doi.org/10.5281/zenodo.25621232) (Concept DOI: `10.5281/zenodo.25621232`; `v1.0.0` Version DOI: `10.5281/zenodo.25621233`)
- **Date**: December 25, 2026

## Main Results (`v2.0.0` — 26/26 Standard-Axiom Declarations)

We extend the rigorously proved frontier of Knor–Škrekovski–Tepeh Conjecture 2
(every connected minimum-Wiener chemical graph of order $n \ge 5$ is $4$-regular)
from $n = 42$ to **$n = 43, 44, 45, 46$**:

1. **Strengthened Moore & Minimizer Lower Bounds (`KSTFrontier/Wiener4Reg.lean`)**:
   - Baseline ($n \ge 8$): $W(G) \ge B_4(n) + 7$.
   - Radius-3 Moore bound ($n \ge 41$): $W(G) \ge B_4(n) + \min(n - 20, 2n - 73)$.
   - Unconditional neighbor-ball bound ($n \ge 50$): $W(G) \ge B_4(n) + \min(2n - 65, 5n - 223, 4n - 150)$.
   - **Minimizer-specific bound (`v2.0.0`, via Observation 3 `adjacent_of_deficient`)**: any putative non-4-regular minimizer satisfies
     $W(G) \ge B_4(n) + 2n - 65$ ($43 \le n \le 45$) and $W(G) \ge B_4(n) + 2n - 64$ ($n \ge 46$).
2. **Kernel-Verified 4-Regular Witnesses (zero `native_decide`)**:
   - $n = 43$: $W = 2286 \le 2291$ ($\Delta = 7$, diam $4$, girth $5$) — `KSTCert43.lean`
   - $n = 44$: $W = 2412 \le 2412$ ($\Delta = 14$, diam $4$, girth $5$) — `KSTCert44.lean`
   - $n = 45$: $W = 2540 < 2545$ ($\Delta = 20$, diam $4$, girth $5$) — `KSTCert45.lean` (`v2.0.0`)
   - $n = 46$: $W = 2672 < 2673$ ($\Delta = 27$, diam $4$, girth $5$) — `KSTCert46.lean` (`v2.0.0`)
   - Open frontier snapshot (`n = 47..60`): `receipts/kst_hits_45_60.json` ($n = 47$ gap `3`, $n = 49$ gap `7`).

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
