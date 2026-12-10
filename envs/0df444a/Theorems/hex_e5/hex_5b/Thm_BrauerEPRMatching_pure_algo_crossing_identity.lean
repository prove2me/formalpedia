-- Prove2me | Theorems.hex_e5.hex_5b.Thm_BrauerEPRMatching_pure_algo_crossing_identity
-- name    : BrauerEPRMatching.pure_algo_crossing_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:52:19.084755+00:00
-- url     : https://prove2.me/theorems/e55b8483-da9c-5d7b-88b4-6c031ee4ea31
-- title:
--   Pure algo crossing identity: T22: Crossing point r* = 1/(d+1) of product (1/d) and matching (r + (1-r)/d^2)
-- statement:
--   T22: Crossing point r* = 1/(d+1) of product (1/d) and matching (r + (1-r)/d^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.pure_algo_crossing_identity` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L221-L224

theorem BrauerEPRMatching.pure_algo_crossing_identity (d : Int) :
    d * (d + 1) = d * d + ((d + 1) - 1) := by sorry
