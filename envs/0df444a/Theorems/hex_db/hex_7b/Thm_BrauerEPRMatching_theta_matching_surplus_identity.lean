-- Prove2me | Theorems.hex_db.hex_7b.Thm_BrauerEPRMatching_theta_matching_surplus_identity
-- name    : BrauerEPRMatching.theta_matching_surplus_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:52:42.602052+00:00
-- url     : https://prove2.me/theorems/db7bf2ed-588a-578e-bd61-b494d80f843d
-- title:
--   Theta matching surplus identity: T26: Exact surplus of (d^2+d-1)/(d(2d-1)) over (d+1)/(2d) for all d
-- statement:
--   T26: Exact surplus of (d^2+d-1)/(d(2d-1)) over (d+1)/(2d) for all d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.theta_matching_surplus_identity` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L272-L279

theorem BrauerEPRMatching.theta_matching_surplus_identity (d : Int) :
    2 * (d * d + d - 1) - (d + 1) * (2 * d - 1) = d - 1 := by sorry
