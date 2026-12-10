-- Prove2me | Theorems.hex_fc.hex_a5.Thm_SinkhornTropicalCore_bipartite_column_dirichlet_identity
-- name    : SinkhornTropicalCore.bipartite_column_dirichlet_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:05:26.898858+00:00
-- url     : https://prove2.me/theorems/fca57099-be41-514e-ae1c-5c6b5a2504b7
-- title:
--   Bipartite column dirichlet identity: Cleared-denominator variance identity for a single column `j` with marginal `b = p₁ + p₂`:
-- statement:
--   Cleared-denominator variance identity for a single column `j` with marginal `b = p₁ + p₂`:
--       `b * (p₁ x₁² + p₂ x₂²) - (p₁ x₁ + p₂ x₂)² = p₁ p₂ (x₁ - x₂)²`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.bipartite_column_dirichlet_identity` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L215-L246

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.bipartite_column_dirichlet_identity (p1 p2 x1 x2 : Int) :
    (p1 + p2) * (p1 * (x1 * x1) + p2 * (x2 * x2)) - (p1 * x1 + p2 * x2) * (p1 * x1 + p2 * x2) =
    p1 * p2 * ((x1 - x2) * (x1 - x2)) := by sorry
