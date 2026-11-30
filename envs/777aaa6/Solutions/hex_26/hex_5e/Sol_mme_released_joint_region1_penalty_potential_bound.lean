-- Prove2me | solution 1 for mme_released_joint_region1_penalty_potential_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T17:29:23.095262+00:00
-- url     : https://prove2.me/submissions/5ea56999-afe5-4205-8d3e-e04c7bd24f4c

import Theorems.hex_8b.hex_b2.Thm_mme_released_joint_interior_penalty_bound
import Theorems.hex_17.hex_74.Thm_mme_released_interior_owner0_cell10_region1_product_dual_penalty
import Theorems.hex_96.hex_cb.Thm_mme_released_interior_owner0_cell13_region1_product_dual_penalty
import Theorems.hex_6a.hex_c2.Thm_mme_released_interior_owner0_cell14_region1_product_dual_penalty
import Theorems.hex_d1.hex_80.Thm_mme_released_interior_owner0_cell15_region1_product_dual_penalty
import Theorems.hex_c9.hex_53.Thm_mme_released_interior_owner0_cell18_region1_product_dual_penalty
import Theorems.hex_39.hex_2e.Thm_mme_released_interior_owner0_cell19_region1_product_dual_penalty
import Theorems.hex_dc.hex_6a.Thm_mme_released_interior_owner0_cell21_region1_product_dual_penalty
import Theorems.hex_93.hex_06.Thm_mme_released_interior_owner0_cell22_region1_product_dual_penalty
import Theorems.hex_ca.hex_20.Thm_mme_released_interior_owner0_cell25_region1_product_dual_penalty
import Theorems.hex_71.hex_8c.Thm_mme_released_interior_owner0_cell26_region1_product_dual_penalty
import Theorems.hex_80.hex_e1.Thm_mme_released_interior_owner0_cell27_region1_product_dual_penalty
import Theorems.hex_ef.hex_d4.Thm_mme_released_interior_owner0_cell28_region1_product_dual_penalty
import Theorems.hex_df.hex_c3.Thm_mme_released_interior_owner0_cell32_region1_product_dual_penalty
import Theorems.hex_91.hex_3a.Thm_mme_released_interior_owner0_cell37_region1_product_dual_penalty
import Theorems.hex_c0.hex_80.Thm_mme_released_interior_owner0_cell40_region1_product_dual_penalty
import Theorems.hex_c7.hex_d2.Thm_mme_released_interior_owner1_cell10_region1_product_dual_penalty
import Theorems.hex_95.hex_89.Thm_mme_released_interior_owner1_cell11_region1_product_dual_penalty
import Theorems.hex_e4.hex_6c.Thm_mme_released_interior_owner1_cell12_region1_product_dual_penalty
import Theorems.hex_8a.hex_4b.Thm_mme_released_interior_owner1_cell14_region1_product_dual_penalty
import Theorems.hex_a0.hex_ac.Thm_mme_released_interior_owner1_cell15_region1_product_dual_penalty
import Theorems.hex_70.hex_6e.Thm_mme_released_interior_owner1_cell18_region1_product_dual_penalty
import Theorems.hex_69.hex_08.Thm_mme_released_interior_owner1_cell19_region1_product_dual_penalty
import Theorems.hex_85.hex_db.Thm_mme_released_interior_owner1_cell21_region1_product_dual_penalty
import Theorems.hex_87.hex_dd.Thm_mme_released_interior_owner1_cell22_region1_product_dual_penalty
import Theorems.hex_ed.hex_e8.Thm_mme_released_interior_owner1_cell25_region1_product_dual_penalty
import Theorems.hex_f9.hex_35.Thm_mme_released_interior_owner1_cell26_region1_product_dual_penalty
import Theorems.hex_ce.hex_14.Thm_mme_released_interior_owner1_cell27_region1_product_dual_penalty
import Theorems.hex_56.hex_61.Thm_mme_released_interior_owner1_cell28_region1_product_dual_penalty
import Theorems.hex_08.hex_f9.Thm_mme_released_interior_owner1_cell32_region1_product_dual_penalty
import Theorems.hex_5d.hex_52.Thm_mme_released_interior_owner1_cell36_region1_product_dual_penalty
import Theorems.hex_31.hex_b2.Thm_mme_released_interior_owner1_cell40_region1_product_dual_penalty
import Theorems.hex_7a.hex_df.Thm_mme_released_interior_owner2_cell10_region1_product_dual_penalty
import Theorems.hex_d2.hex_fd.Thm_mme_released_interior_owner2_cell11_region1_product_dual_penalty
import Theorems.hex_e2.hex_e6.Thm_mme_released_interior_owner2_cell12_region1_product_dual_penalty
import Theorems.hex_26.hex_d0.Thm_mme_released_interior_owner2_cell15_region1_product_dual_penalty
import Theorems.hex_a2.hex_56.Thm_mme_released_interior_owner2_cell19_region1_product_dual_penalty
import Theorems.hex_2e.hex_bf.Thm_mme_released_interior_owner2_cell20_region1_product_dual_penalty
import Theorems.hex_3c.hex_b2.Thm_mme_released_interior_owner2_cell21_region1_product_dual_penalty
import Theorems.hex_59.hex_51.Thm_mme_released_interior_owner2_cell22_region1_product_dual_penalty
import Theorems.hex_6d.hex_98.Thm_mme_released_interior_owner2_cell27_region1_product_dual_penalty
import Theorems.hex_ae.hex_92.Thm_mme_released_interior_owner2_cell31_region1_product_dual_penalty
import Theorems.hex_62.hex_25.Thm_mme_released_interior_owner2_cell33_region1_product_dual_penalty
import Theorems.hex_f5.hex_1b.Thm_mme_released_interior_owner2_cell36_region1_product_dual_penalty
import Theorems.hex_6a.hex_1e.Thm_mme_released_interior_owner2_cell37_region1_product_dual_penalty
import Theorems.hex_a1.hex_05.Thm_mme_released_interior_owner2_cell40_region1_product_dual_penalty
import Theorems.hex_08.hex_89.Thm_mme_released_interior_owner3_cell10_region1_product_dual_penalty
import Theorems.hex_10.hex_62.Thm_mme_released_interior_owner3_cell13_region1_product_dual_penalty
import Theorems.hex_8a.hex_9c.Thm_mme_released_interior_owner3_cell14_region1_product_dual_penalty
import Theorems.hex_07.hex_27.Thm_mme_released_interior_owner3_cell15_region1_product_dual_penalty
import Theorems.hex_bb.hex_23.Thm_mme_released_interior_owner3_cell20_region1_product_dual_penalty
import Theorems.hex_72.hex_91.Thm_mme_released_interior_owner3_cell21_region1_product_dual_penalty
import Theorems.hex_2b.hex_ee.Thm_mme_released_interior_owner3_cell22_region1_product_dual_penalty
import Theorems.hex_23.hex_8e.Thm_mme_released_interior_owner3_cell26_region1_product_dual_penalty
import Theorems.hex_de.hex_ab.Thm_mme_released_interior_owner3_cell31_region1_product_dual_penalty
import Theorems.hex_42.hex_4e.Thm_mme_released_interior_owner3_cell33_region1_product_dual_penalty
import Theorems.hex_35.hex_56.Thm_mme_released_interior_owner3_cell36_region1_product_dual_penalty
import Theorems.hex_0c.hex_cd.Thm_mme_released_interior_owner3_cell37_region1_product_dual_penalty
import Theorems.hex_7a.hex_c1.Thm_mme_released_interior_owner3_cell40_region1_product_dual_penalty
import Theorems.hex_9a.hex_13.Thm_mme_released_interior_owner4_cell10_region1_product_dual_penalty
import Theorems.hex_fc.hex_a3.Thm_mme_released_interior_owner4_cell11_region1_product_dual_penalty
import Theorems.hex_c1.hex_97.Thm_mme_released_interior_owner4_cell12_region1_product_dual_penalty
import Theorems.hex_e2.hex_bf.Thm_mme_released_interior_owner4_cell14_region1_product_dual_penalty
import Theorems.hex_a2.hex_90.Thm_mme_released_interior_owner4_cell15_region1_product_dual_penalty
import Theorems.hex_da.hex_af.Thm_mme_released_interior_owner4_cell18_region1_product_dual_penalty
import Theorems.hex_2f.hex_2f.Thm_mme_released_interior_owner4_cell19_region1_product_dual_penalty
import Theorems.hex_8c.hex_f9.Thm_mme_released_interior_owner4_cell20_region1_product_dual_penalty
import Theorems.hex_6d.hex_64.Thm_mme_released_interior_owner4_cell21_region1_product_dual_penalty
import Theorems.hex_da.hex_27.Thm_mme_released_interior_owner4_cell25_region1_product_dual_penalty
import Theorems.hex_c4.hex_b2.Thm_mme_released_interior_owner4_cell27_region1_product_dual_penalty
import Theorems.hex_fe.hex_fb.Thm_mme_released_interior_owner4_cell32_region1_product_dual_penalty
import Theorems.hex_c3.hex_8d.Thm_mme_released_interior_owner4_cell33_region1_product_dual_penalty
import Theorems.hex_77.hex_65.Thm_mme_released_interior_owner4_cell36_region1_product_dual_penalty
import Theorems.hex_b7.hex_14.Thm_mme_released_interior_owner4_cell37_region1_product_dual_penalty
import Theorems.hex_e7.hex_f2.Thm_mme_released_interior_owner4_cell40_region1_product_dual_penalty
import Theorems.hex_6a.hex_01.Thm_mme_released_interior_owner5_cell10_region1_product_dual_penalty
import Theorems.hex_1e.hex_c7.Thm_mme_released_interior_owner5_cell13_region1_product_dual_penalty
import Theorems.hex_17.hex_10.Thm_mme_released_interior_owner5_cell14_region1_product_dual_penalty
import Theorems.hex_b6.hex_d7.Thm_mme_released_interior_owner5_cell15_region1_product_dual_penalty
import Theorems.hex_71.hex_d6.Thm_mme_released_interior_owner5_cell20_region1_product_dual_penalty
import Theorems.hex_8d.hex_4a.Thm_mme_released_interior_owner5_cell21_region1_product_dual_penalty
import Theorems.hex_ca.hex_a9.Thm_mme_released_interior_owner5_cell22_region1_product_dual_penalty
import Theorems.hex_d1.hex_4c.Thm_mme_released_interior_owner5_cell26_region1_product_dual_penalty
import Theorems.hex_45.hex_91.Thm_mme_released_interior_owner5_cell28_region1_product_dual_penalty
import Theorems.hex_3b.hex_dd.Thm_mme_released_interior_owner5_cell31_region1_product_dual_penalty
import Theorems.hex_ba.hex_43.Thm_mme_released_interior_owner5_cell32_region1_product_dual_penalty
import Theorems.hex_7d.hex_76.Thm_mme_released_interior_owner5_cell36_region1_product_dual_penalty
import Theorems.hex_31.hex_f0.Thm_mme_released_interior_owner5_cell37_region1_product_dual_penalty
import Theorems.hex_b5.hex_34.Thm_mme_released_interior_owner5_cell40_region1_product_dual_penalty

open scoped BigOperators
open MME MME.RegionRate MME.ReleasedJointInterior MME.MoreAsymmetryExactSeed

private def boundNumerator (j : Fin 270) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1671, 431, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 414, 1649, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1641, 1, 1, 0, 0, 0, 0, 440, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1591, 1, 1, 0, 0, 0, 428, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 400, 1, 0, 0, 0, 1, 0, 1592, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 407, 1, 1, 0, 0, 0, 1564, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] : List ℕ).getD j.val 0

private def bound (j : Fin 270) : ℚ :=
  (boundNumerator j : ℚ) / 1000000000

/-- The full pooled regional penalty has an exact rational upper bound,
normalized by one released outer block. Physical masses are retained. -/
theorem solution :
    penaltyPotential (size 1 1) (splitCount 1 1) ≤
      (denominator : ℝ) ^ 5 * (397 / 1000000000 : ℝ) := by
  have hcases : ∀ j : Fin 270, 0 < size 1 1 j →
      j ∈ ([10, 13, 14, 15, 18, 19, 21, 22, 25, 26, 27, 28, 32, 37, 40, 55, 56, 57, 59, 60, 63, 64, 66, 67, 70, 71, 72, 73, 77, 81, 85, 100, 101, 102, 105, 109, 110, 111, 112, 117, 121, 123, 126, 127, 130, 145, 148, 149, 150, 155, 156, 157, 161, 166, 168, 171, 172, 175, 190, 191, 192, 194, 195, 198, 199, 200, 201, 205, 207, 212, 213, 216, 217, 220, 235, 238, 239, 240, 245, 246, 247, 251, 253, 256, 257, 261, 262, 265] : List (Fin 270)) := by
    decide +kernel
  have h := mme_released_joint_interior_penalty_bound 1 1
    (fun j => (bound j : ℝ)) ?_
  · have hc : (∑ j : Fin 270,
        (size 1 1 j : ℚ) * bound j) ≤
        (denominator : ℚ) ^ 5 * (397 / 1000000000 : ℚ) := by
      decide +kernel
    have hcR := (Rat.cast_le (K := ℝ)).2 hc
    push_cast at hcR
    exact h.trans hcR
  · intro j hj
    have hjcases := hcases j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjcases
    rcases hjcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 10 =>
          (ReleasedInterior.splitWeight 0 10 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell10_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 13 =>
          (ReleasedInterior.splitWeight 0 13 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell13_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 14 =>
          (ReleasedInterior.splitWeight 0 14 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell14_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 15 =>
          (ReleasedInterior.splitWeight 0 15 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell15_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 18 =>
          (ReleasedInterior.splitWeight 0 18 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell18_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 19 =>
          (ReleasedInterior.splitWeight 0 19 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell19_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 21 =>
          (ReleasedInterior.splitWeight 0 21 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell21_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 22 =>
          (ReleasedInterior.splitWeight 0 22 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell22_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 25 =>
          (ReleasedInterior.splitWeight 0 25 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell25_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 26 =>
          (ReleasedInterior.splitWeight 0 26 1 c : ℝ) / 1000000000000) ≤
          ((1671 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell26_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 27 =>
          (ReleasedInterior.splitWeight 0 27 1 c : ℝ) / 1000000000000) ≤
          ((431 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell27_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 28 =>
          (ReleasedInterior.splitWeight 0 28 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell28_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 32 =>
          (ReleasedInterior.splitWeight 0 32 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell32_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 37 =>
          (ReleasedInterior.splitWeight 0 37 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell37_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 40 =>
          (ReleasedInterior.splitWeight 0 40 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner0_cell40_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 10 =>
          (ReleasedInterior.splitWeight 1 10 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell10_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 11 =>
          (ReleasedInterior.splitWeight 1 11 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell11_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 12 =>
          (ReleasedInterior.splitWeight 1 12 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell12_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 14 =>
          (ReleasedInterior.splitWeight 1 14 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell14_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 15 =>
          (ReleasedInterior.splitWeight 1 15 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell15_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 18 =>
          (ReleasedInterior.splitWeight 1 18 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell18_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 19 =>
          (ReleasedInterior.splitWeight 1 19 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell19_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 21 =>
          (ReleasedInterior.splitWeight 1 21 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell21_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 22 =>
          (ReleasedInterior.splitWeight 1 22 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell22_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 25 =>
          (ReleasedInterior.splitWeight 1 25 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell25_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 26 =>
          (ReleasedInterior.splitWeight 1 26 1 c : ℝ) / 1000000000000) ≤
          ((414 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      convert mme_released_interior_owner1_cell26_region1_product_dual_penalty using 1
      norm_num
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 27 =>
          (ReleasedInterior.splitWeight 1 27 1 c : ℝ) / 1000000000000) ≤
          ((1649 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell27_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 28 =>
          (ReleasedInterior.splitWeight 1 28 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell28_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 32 =>
          (ReleasedInterior.splitWeight 1 32 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell32_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 36 =>
          (ReleasedInterior.splitWeight 1 36 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell36_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 40 =>
          (ReleasedInterior.splitWeight 1 40 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner1_cell40_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 10 =>
          (ReleasedInterior.splitWeight 2 10 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell10_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 11 =>
          (ReleasedInterior.splitWeight 2 11 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell11_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 12 =>
          (ReleasedInterior.splitWeight 2 12 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell12_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 15 =>
          (ReleasedInterior.splitWeight 2 15 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell15_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 19 =>
          (ReleasedInterior.splitWeight 2 19 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell19_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 20 =>
          (ReleasedInterior.splitWeight 2 20 1 c : ℝ) / 1000000000000) ≤
          ((1641 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell20_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 21 =>
          (ReleasedInterior.splitWeight 2 21 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell21_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 22 =>
          (ReleasedInterior.splitWeight 2 22 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell22_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 27 =>
          (ReleasedInterior.splitWeight 2 27 1 c : ℝ) / 1000000000000) ≤
          ((440 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      convert mme_released_interior_owner2_cell27_region1_product_dual_penalty using 1
      norm_num
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 31 =>
          (ReleasedInterior.splitWeight 2 31 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell31_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 33 =>
          (ReleasedInterior.splitWeight 2 33 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell33_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 36 =>
          (ReleasedInterior.splitWeight 2 36 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell36_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 37 =>
          (ReleasedInterior.splitWeight 2 37 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell37_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 40 =>
          (ReleasedInterior.splitWeight 2 40 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner2_cell40_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 10 =>
          (ReleasedInterior.splitWeight 3 10 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell10_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 13 =>
          (ReleasedInterior.splitWeight 3 13 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell13_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 14 =>
          (ReleasedInterior.splitWeight 3 14 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell14_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 15 =>
          (ReleasedInterior.splitWeight 3 15 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell15_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 20 =>
          (ReleasedInterior.splitWeight 3 20 1 c : ℝ) / 1000000000000) ≤
          ((1591 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell20_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 21 =>
          (ReleasedInterior.splitWeight 3 21 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell21_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 22 =>
          (ReleasedInterior.splitWeight 3 22 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell22_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 26 =>
          (ReleasedInterior.splitWeight 3 26 1 c : ℝ) / 1000000000000) ≤
          ((428 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      convert mme_released_interior_owner3_cell26_region1_product_dual_penalty using 1
      norm_num
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 31 =>
          (ReleasedInterior.splitWeight 3 31 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell31_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 33 =>
          (ReleasedInterior.splitWeight 3 33 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell33_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 36 =>
          (ReleasedInterior.splitWeight 3 36 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell36_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 37 =>
          (ReleasedInterior.splitWeight 3 37 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell37_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 40 =>
          (ReleasedInterior.splitWeight 3 40 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner3_cell40_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 10 =>
          (ReleasedInterior.splitWeight 4 10 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell10_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 11 =>
          (ReleasedInterior.splitWeight 4 11 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell11_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 12 =>
          (ReleasedInterior.splitWeight 4 12 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell12_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 14 =>
          (ReleasedInterior.splitWeight 4 14 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell14_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 15 =>
          (ReleasedInterior.splitWeight 4 15 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell15_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 18 =>
          (ReleasedInterior.splitWeight 4 18 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell18_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 19 =>
          (ReleasedInterior.splitWeight 4 19 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell19_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 20 =>
          (ReleasedInterior.splitWeight 4 20 1 c : ℝ) / 1000000000000) ≤
          ((400 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      convert mme_released_interior_owner4_cell20_region1_product_dual_penalty using 1
      norm_num
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 21 =>
          (ReleasedInterior.splitWeight 4 21 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell21_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 25 =>
          (ReleasedInterior.splitWeight 4 25 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell25_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 27 =>
          (ReleasedInterior.splitWeight 4 27 1 c : ℝ) / 1000000000000) ≤
          ((1592 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      convert mme_released_interior_owner4_cell27_region1_product_dual_penalty using 1
      norm_num
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 32 =>
          (ReleasedInterior.splitWeight 4 32 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell32_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 33 =>
          (ReleasedInterior.splitWeight 4 33 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell33_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 36 =>
          (ReleasedInterior.splitWeight 4 36 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell36_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 37 =>
          (ReleasedInterior.splitWeight 4 37 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell37_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 40 =>
          (ReleasedInterior.splitWeight 4 40 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner4_cell40_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 10 =>
          (ReleasedInterior.splitWeight 5 10 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell10_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 13 =>
          (ReleasedInterior.splitWeight 5 13 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell13_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 14 =>
          (ReleasedInterior.splitWeight 5 14 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell14_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 15 =>
          (ReleasedInterior.splitWeight 5 15 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell15_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 20 =>
          (ReleasedInterior.splitWeight 5 20 1 c : ℝ) / 1000000000000) ≤
          ((407 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell20_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 21 =>
          (ReleasedInterior.splitWeight 5 21 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell21_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 22 =>
          (ReleasedInterior.splitWeight 5 22 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell22_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 26 =>
          (ReleasedInterior.splitWeight 5 26 1 c : ℝ) / 1000000000000) ≤
          ((1564 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      convert mme_released_interior_owner5_cell26_region1_product_dual_penalty using 1
      norm_num
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 28 =>
          (ReleasedInterior.splitWeight 5 28 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell28_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 31 =>
          (ReleasedInterior.splitWeight 5 31 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell31_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 32 =>
          (ReleasedInterior.splitWeight 5 32 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell32_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 36 =>
          (ReleasedInterior.splitWeight 5 36 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell36_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 37 =>
          (ReleasedInterior.splitWeight 5 37 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell37_region1_product_dual_penalty
    · subst j
      change Real.log 2 * RecursiveThinSplit.entropyPenalty
        (fun c : ReleasedInterior.Split 40 =>
          (ReleasedInterior.splitWeight 5 40 1 c : ℝ) / 1000000000000) ≤
          ((1 / 1000000000 : ℚ) : ℝ)
      norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
      exact mme_released_interior_owner5_cell40_region1_product_dual_penalty


#print axioms solution
