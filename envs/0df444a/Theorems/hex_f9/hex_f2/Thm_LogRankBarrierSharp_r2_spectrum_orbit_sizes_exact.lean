-- Prove2me | Theorems.hex_f9.hex_f2.Thm_LogRankBarrierSharp_r2_spectrum_orbit_sizes_exact
-- name    : LogRankBarrierSharp.r2_spectrum_orbit_sizes_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:52:51.050425+00:00
-- url     : https://prove2.me/theorems/f9f21c46-9c55-51b1-a245-fc0efb13e0b1
-- title:
--   R2 spectrum orbit sizes exact: **Theorem 3F (Exact `N`-Scaled Orbit Distinctness for `r(a) = 2` Realizations `d ∈ {6, 8, 12}`):**
-- statement:
--   **Theorem 3F (Exact `N`-Scaled Orbit Distinctness for `r(a) = 2` Realizations `d ∈ {6, 8, 12}`):**
--       For EVERY nonzero integer `N`, scaling the `S_3`-orbit of `(1,-1,0)`, the `D_4`-orbit of
--       `(1,2)`, and the `D_6`-orbit of `(1,2,-3)` by `N` yields `6`, `8`, and `12` pairwise distinct
--       exponent vectors, sealing `[Q(β_d^N) : Q] = d` for all `N ≥ 1` (`d_rad(β_d) = d`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankBarrierSharp.r2_spectrum_orbit_sizes_exact` from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1302-L1316

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.r2_spectrum_orbit_sizes_exact (N : Int) (hN : N ≠ 0) :
    (orbit6Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))).length = 6 ∧
    allDistinct (orbit6Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))) = true ∧
    (orbit8Base.map (fun v => (N * v.1, N * v.2))).length = 8 ∧
    allDistinct (orbit8Base.map (fun v => (N * v.1, N * v.2))) = true ∧
    (orbit12Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))).length = 12 ∧
    allDistinct (orbit12Base.map (fun v => (N * v.1, N * v.2.1, N * v.2.2))) = true := by sorry
