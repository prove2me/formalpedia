-- Prove2me | solution 1 for mme_released_global_owner3_profile_rate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T02:48:29.181633+00:00
-- url     : https://prove2.me/submissions/1c1c6979-33f9-46dd-a010-3a5f7c8239bc

import Theorems.hex_c0.hex_80.Thm_mme_released_global_owner3_product_dual_penalty
import Theorems.hex_2b.hex_44.Thm_mme_released_global_owner3_coarse_entropy_bound
import Theorems.hex_83.hex_66.Thm_mme_released_global_owner3_mode1_word_entropy_bound
import Theorems.hex_4d.hex_9a.Thm_mme_released_global_owner3_mode2_word_entropy_bound
import Theorems.hex_5e.hex_7e.Thm_mme_released_global_owner3_mode1_compatibility_entropy_bound
import Theorems.hex_0a.hex_e4.Thm_mme_released_global_owner3_mode2_compatibility_entropy_bound

open scoped BigOperators
open MME MME.ReleasedGlobal MME.MoreAsymmetryExactSeed

/-- The minimum of the three complete actual outer rates retains a
certified rational lower bound. -/
theorem solution :
    (1490666463 / 1000000000 : ℝ) ≤ (profile 3).rate (fun _ ↦ 1) := by
  have hc0 := mme_released_global_owner3_coarse_entropy_bound 0
  change (1490681631 / 1000000000 : ℝ) ≤ (profile 3).coarse 0 0 at hc0
  have hc1 := mme_released_global_owner3_coarse_entropy_bound 1
  change (1489862863 / 1000000000 : ℝ) ≤ (profile 3).coarse 1 0 at hc1
  have hc2 := mme_released_global_owner3_coarse_entropy_bound 2
  change (1488368925 / 1000000000 : ℝ) ≤ (profile 3).coarse 2 0 at hc2
  have hp := mme_released_global_owner3_product_dual_penalty
  change Real.log 2 * MME.RecursiveThinSplit.entropyPenalty ((profile 3).1 0) ≤
    (15168 / 1000000000 : ℝ) at hp
  have hw1 := mme_released_global_owner3_mode1_word_entropy_bound
  have hk1 := mme_released_global_owner3_mode1_compatibility_entropy_bound
  have hw2 := mme_released_global_owner3_mode2_word_entropy_bound
  have hk2 := mme_released_global_owner3_mode2_compatibility_entropy_bound
  simp only [GlobalCW.EntropyProfile.rate, Fin.sum_univ_one, one_mul]
  refine le_min ?_ (le_min ?_ ?_) <;> nlinarith


#print axioms solution
