-- Prove2me | Theorems.hex_fa.hex_85.Thm_BrauerEPRMatching_k3_even_frustration_gap
-- name    : BrauerEPRMatching.k3_even_frustration_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T05:52:13.095805+00:00
-- url     : https://prove2.me/theorems/fa85e906-193c-5579-a995-6b65d45e054f
-- title:
--   K3 even frustration gap: T21: Strict frustration gap on K_3 in even dimension: (d + 2) - (d + 1) = 1 > 0
-- statement:
--   T21: Strict frustration gap on K_3 in even dimension: (d + 2) - (d + 1) = 1 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BrauerEPRMatching.k3_even_frustration_gap` from `src/lean/BrauerEPRMatching.lean` (`ARR-2026-6801D2BV4F822BHZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Edmonds-Blossom Matching Polytope Law for Maximally Entangled Qudit Hamiltonians: Surjective Matching-Filtration Duality, Equality Rigidity, Odd-Dimension T", AIRR.SCIENCE record ARR-2026-6801D2BV4F822BHZ, https://airr.science/papers/ARR-2026-6801D2BV4F822BHZ/ — src/lean/BrauerEPRMatching.lean#L212-L215

theorem BrauerEPRMatching.k3_even_frustration_gap (d : Int) (hd : 2 ≤ d) :
    d + 1 < d + 2 ∧ 0 < d := by sorry
