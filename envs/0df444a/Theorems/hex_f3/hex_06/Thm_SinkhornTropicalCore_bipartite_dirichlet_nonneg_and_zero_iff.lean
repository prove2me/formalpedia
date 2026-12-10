-- Prove2me | Theorems.hex_f3.hex_06.Thm_SinkhornTropicalCore_bipartite_dirichlet_nonneg_and_zero_iff
-- name    : SinkhornTropicalCore.bipartite_dirichlet_nonneg_and_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:06:57.474023+00:00
-- url     : https://prove2.me/theorems/f306cc1e-4a2a-5cb4-ba64-11ceca4e3991
-- title:
--   Bipartite dirichlet nonneg and zero iff: Theorem 5 (Exact Bipartite Dirichlet Positivity & Kernel Characterization):
-- statement:
--   Theorem 5 (Exact Bipartite Dirichlet Positivity & Kernel Characterization):
--       When `p₁ > 0` and `p₂ > 0`, the cleared-denominator column Dirichlet energy is
--       nonnegative and vanishes if and only if `x₁ = x₂` (proving `ker(I - J₀)` consists
--       precisely of component-constant vectors, Theorem 2.1(a)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.bipartite_dirichlet_nonneg_and_zero_iff` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L248-L272

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.bipartite_dirichlet_nonneg_and_zero_iff (p1 p2 x1 x2 : Int)
    (hp1 : 0 < p1) (hp2 : 0 < p2) :
    0 ≤ (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) ∧
    ((p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) = 0 ↔
      x1 = x2) := by sorry
