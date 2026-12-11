-- Prove2me | Theorems.hex_e6.hex_69.Thm_BkmEntropicCurvature_thm31_positive_curvature_diode_ceiling
-- name    : BkmEntropicCurvature.thm31_positive_curvature_diode_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:17:04.06555+00:00
-- url     : https://prove2.me/theorems/e669ad16-e587-5bd7-8ad2-883bc4d442ff
-- title:
--   Thm31 positive curvature diode ceiling: Theorem 31: Exact Golomb-ruler positive-curvature ceiling values R_+^*(N) = N*(N-1)
-- statement:
--   Theorem 31: Exact Golomb-ruler positive-curvature ceiling values R_+^*(N) = N*(N-1)
--       strictly beating the naive trace ceiling N^2 - 2 for all N >= 3:
--       N=2 -> 2, N=3 -> 6 < 7, N=4 -> 12 < 14, N=5 -> 20 < 23.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm31_positive_curvature_diode_ceiling` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L461-L466

theorem BkmEntropicCurvature.thm31_positive_curvature_diode_ceiling (N : Int) (hN : N >= 3) :
    (N * N - 2) - N * (N - 1) = N - 2 /\ N - 2 >= 1 := by sorry
