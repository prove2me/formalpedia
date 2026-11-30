-- Prove2me | Theorems.hex_e1.hex_87.Thm_CityLWE_searchHard_implies_decisionHard
-- name    : CityLWE.searchHard_implies_decisionHard
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-27T21:05:20.926874+00:00
-- url     : https://prove2.me/theorems/e187ff66-c6e5-5d8c-9a78-4753de86228c
-- title:
--   Recovering a secret using a decision distinguisher
-- statement:
--   Let the dimension equal the security parameter. Let the prime modulus be unary polynomial-time computable and polynomially bounded in the dimension. Fix any family of modular error laws. If every uniform polynomial-time solver has negligible exact recovery probability for every allowed sample schedule, every uniform polynomial-time distinguisher has negligible advantage for every such schedule.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Lemmas 4.1 and 4.2. https://cims.nyu.edu/~regev/papers/qcrypto.pdf

import Definitions.hex_aa.hex_3e.Def_CityLWE_DecisionExperiment
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem searchHard_implies_decisionHard (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (χ : (n : ℕ) → PMF (ZMod (q n))) :
    SearchHard id q χ → DecisionHard id q χ := by sorry
end CityLWE
