-- Prove2me | Theorems.hex_eb.hex_e4.Thm_BrauerEPRMatching_pure_product_regime_bound
-- name    : BrauerEPRMatching.pure_product_regime_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:52:24.882287+00:00
-- url     : https://prove2.me/theorems/ebe475ee-4ac6-5e47-8653-d215ad313a29
-- title:
--   Pure product regime bound: T23: Pure product bound when r <= 1/(d+1): 2d <= (d+1)*(1 + (d-1)*r) in integer form
-- statement:
--   T23: Pure product bound when r <= 1/(d+1): 2d <= (d+1)*(1 + (d-1)*r) in integer form.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.pure_product_regime_bound` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L226-L245

theorem BrauerEPRMatching.pure_product_regime_bound (d r_num r_den : Int)
    (hd : 2 ≤ d) (hr : r_num * (d + 1) ≤ r_den) :
    (d + 1) * (r_den + (d - 1) * r_num) ≤ 2 * d * r_den := by sorry
