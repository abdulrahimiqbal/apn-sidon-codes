# Subfield Affine-Fiber Infinite Family of Binary Distance-5 Codes and a Quasi-Perfect `[287, 270, 5]_2` Code

Lean 4 (v4.36.0 / Mathlib v4.36.0) machine-verified formalization and certificates for two new results on binary double-error-correcting linear codes `[n, n - r, 5]_2` and Sidon sets in `F_2^r`:

1. **Explicit Infinite Family for All Odd `h ≥ 3` (`r = 4h + 1 = 13, 21, 29, 37, ...`):**
   Using the Gold core `F(x) = x^3` on `L = GF(2^{2h})` and all `2^h` subfield fibers `y ∈ K = GF(2^h)` with offsets `t_y = ω^2 y^3` (`ω ∈ GF(4) \ GF(2)`), we prove the explicit search-free Sidon set
   $$S_h = \{(0, x, x^3) : x \in L\} \cup \{(1, 0, 0)\} \cup \bigcup_{y \in K^*} \{(1, y, \omega^2 y^3),\; (1, y, \omega^2 y^3 + \phi(y))\}$$
   has exact cardinality `2^{2h} + 2^{h+1} - 1` and yields binary linear `[2^{2h} + 2^{h+1} - 2, 2^{2h} + 2^{h+1} - 4h - 3, 5]_2` codes with distance-optimal overall parity extensions `[2^{2h} + 2^{h+1} - 1, 2^{2h} + 2^{h+1} - 4h - 3, 6]_2`.
   - Strictly improves the best known proved infinite family in `F_2^{4h+1}` (Czerwinski–Pott, JCTA 2026; Thornburgh, 2025: `2^{2h} + √2 · 2^h + O(1)`) by a multiplicative factor of `√2` on the second-order term for all odd `h ≥ 5`.
   - At `r = 21` (`h = 5`), yields `[1086, 1065, 5]_2` (Sidon size `1087`, `+18` over Thornburgh's `1069`).

2. **World-Record Quasi-Perfect `[287, 270, 5]_2` Codes at `r = 17`:**
   - Improves Grauman & Sobolev's December 2026 record `[283, 266, 5]_2` (`arXiv:2612.18678`) by `+4` columns (Sidon size `288`, `+9` over Thornburgh's `279`), achieved on the pure classical Gold core `F(x) = x^3` over `GF(2^8)` (and independently on Grauman & Sobolev's switched core `F_8`, with distinct weight-5 codeword counts `155,997` vs. `156,320`, hence pairwise inequivalent!).
   - Both codes have covering radius `3` (quasi-perfect) and distance-optimal `[288, 270, 6]_2` parity extensions.
   - We also settle Grauman & Sobolev's open fixed-label optimum on `Y_8` (exact maximum `28`, closing `[28, 30]`) and prove a clean combinatorial obstruction in `F_2^5` (`ApnSidon/Dim5Obstruction.lean`): no 7-point Sidon set in `F_2^5` avoids all three nonzero vectors of a 2-dimensional subspace.

## Verification
- **Lean 4 (zero `sorry`, standard axioms only):** See `CheckAxioms.lean` and GitHub Actions CI (`Lean Build & Axiom Audit`).
- **Independent Python verifier:** Run `python3 certificates/verify_all.py`.
