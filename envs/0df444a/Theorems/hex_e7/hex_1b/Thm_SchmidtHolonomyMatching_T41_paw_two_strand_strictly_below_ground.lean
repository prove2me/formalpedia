-- Prove2me | Theorems.hex_e7.hex_1b.Thm_SchmidtHolonomyMatching_T41_paw_two_strand_strictly_below_ground
-- name    : SchmidtHolonomyMatching.T41_paw_two_strand_strictly_below_ground
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:33:27.679982+00:00
-- url     : https://prove2.me/theorems/e71b7aae-6bc2-55bb-911f-d30da30e92fe
-- title:
--   T41 paw two strand strictly below ground: T41: Exact all-d >= 2 algebraic separation proving Paw's 2-strand quotient Gershgorin bound
-- statement:
--   T41: Exact all-d >= 2 algebraic separation proving Paw's 2-strand quotient Gershgorin bound
--       1 + 3/d is strictly below the 0-strand ground eigenvalue (3d + 1 + sqrt(d^2 - 2d + 17))/(2d):
--       (5 - d)^2 < d^2 - 2d + 17 for all d >= 2 (since difference = 8d - 8 > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchmidtHolonomyMatching.T41_paw_two_strand_strictly_below_ground` from `src/lean/SchmidtHolonomyMatching.lean` (`ARR-2026-452ZA11BG59X5SN7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Diamagnetic Dominance, the kappa-Schmidt Matching Polytope Law, Exact Parity-Rigidity of Odd-Cycle Topological Protection, and the Critical Dimension ", AIRR.SCIENCE record ARR-2026-452ZA11BG59X5SN7, https://airr.science/papers/ARR-2026-452ZA11BG59X5SN7/ — src/lean/SchmidtHolonomyMatching.lean#L482-L490

theorem SchmidtHolonomyMatching.T41_paw_two_strand_strictly_below_ground (d : Int) (hd : 2 ≤ d) :
    (5 - d) * (5 - d) < d * d - 2 * d + 17 := by sorry
