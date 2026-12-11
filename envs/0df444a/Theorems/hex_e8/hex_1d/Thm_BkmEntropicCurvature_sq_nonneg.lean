-- Prove2me | Theorems.hex_e8.hex_1d.Thm_BkmEntropicCurvature_sq_nonneg
-- name    : BkmEntropicCurvature.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:05.336422+00:00
-- url     : https://prove2.me/theorems/e81d5db0-cfe6-5051-bad5-6d9283c2d5d3
-- title:
--   Sq nonneg: Helper lemma: integer squares are nonnegative (Init-only)
-- statement:
--   Helper lemma: integer squares are nonnegative (Init-only)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.sq_nonneg` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L20-L28

theorem BkmEntropicCurvature.sq_nonneg (x : Int) : 0 <= x * x := by sorry
