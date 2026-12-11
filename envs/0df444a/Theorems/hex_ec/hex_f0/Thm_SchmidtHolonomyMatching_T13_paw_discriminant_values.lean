-- Prove2me | Theorems.hex_ec.hex_f0.Thm_SchmidtHolonomyMatching_T13_paw_discriminant_values
-- name    : SchmidtHolonomyMatching.T13_paw_discriminant_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:30:57.627583+00:00
-- url     : https://prove2.me/theorems/ecf0697a-0a8d-5492-93b5-2e98a621bf4b
-- title:
--   T13 paw discriminant values: T13: Exact Paw d=2, 3, 4 discriminant values (17, 20, 25 = 5^2 -> exact 9/4 at d=4!)
-- statement:
--   T13: Exact Paw d=2, 3, 4 discriminant values (17, 20, 25 = 5^2 -> exact 9/4 at d=4!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T13_paw_discriminant_values` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L164-L169

theorem SchmidtHolonomyMatching.T13_paw_discriminant_values :
    (2 * 2 - 2 * 2 + 17 : Int) = 17 ∧
    (3 * 3 - 2 * 3 + 17 : Int) = 20 ∧
    (4 * 4 - 2 * 4 + 17 : Int) = 25 := by sorry
