-- Prove2me | Theorems.hex_e0.hex_2d.Thm_NonTracialAsymmetricBsm_thm27_chiral_c3_strict_monotonicity
-- name    : NonTracialAsymmetricBsm.thm27_chiral_c3_strict_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:17:18.935929+00:00
-- url     : https://prove2.me/theorems/e02d3679-eb0b-5fdd-a8c7-a7fd0487dae4
-- title:
--   Thm27 chiral c3 strict monotonicity: Theorem 27 (Strict Monotonicity of Chiral Cycle C_3(p, 1-p) on s = pq in (0, 1/4]):
-- statement:
--   Theorem 27 (Strict Monotonicity of Chiral Cycle C_3(p, 1-p) on s = pq in (0, 1/4]):
--       For s = u/D (0 < 4*u <= D), implicit differentiation gives dF_3/ds = (2*lam - 3*s^2)/(4*s^2).
--       Evaluating F_3(s, 3*s^2/2) = (9*s^4 - 5*s^2 - 6*s + 6)/4 > 0 and 3*s^2/2 < tr_3/2
--       proves lam_min(s) > 3*s^2/2, hence lam_min'(s) > 0 strictly for all s in (0, 1/4]!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm27_chiral_c3_strict_monotonicity` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L668-L705

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm27_chiral_c3_strict_monotonicity (D u : Int) (hu : 0 < u) (h4u : 4 * u ≤ D) :
    0 < 9 * u ^ 4 - 5 * u ^ 2 * D ^ 2 - 6 * u * D ^ 3 + 6 * D ^ 4 ∧
    18 * u ^ 3 < (3 * D + 5 * u) * D ^ 2 := by sorry
