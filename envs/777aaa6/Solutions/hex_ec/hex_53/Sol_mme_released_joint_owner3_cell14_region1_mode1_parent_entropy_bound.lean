-- Prove2me | solution 1 for mme_released_joint_owner3_cell14_region1_mode1_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T17:57:33.992468+00:00
-- url     : https://prove2.me/submissions/d1b61a40-3873-42c1-8480-346dd9351b9d

import Theorems.hex_20.hex_d0.Thm_mme_parent_mixture_rational_identity
import Theorems.hex_55.hex_f6.Thm_mme_rational_entropy_log_bounds
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_3d.hex_48.Def_mme_released_joint_interior_profiles

open scoped BigOperators
open MME MME.RegionRate MME.ReleasedJointInterior MME.RecursiveYZ
open MME.MoreAsymmetryExactSeed MME.CompleteSplit

private def wordIndex (w : Fin 2 → CompleteWord 2) : ℕ :=
  27 * (w 0 0).val + 9 * (w 0 1).val + 3 * (w 1 0).val + (w 1 1).val

private def pNumerator (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3516350566500000000000000000000000, 0, 0, 0, 0, 0, 4656670507797945593351000000000000, 0, 4656670507797945593351000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3516350566500000000000000000000000, 0, 0, 0, 0, 0, 237170330271404108813298000000000000, 0, 237170330271404108813298000000000000, 0, 0, 0, 4656669170282400384035000000000000, 0, 237170224088435199231930000000000000, 0, 4656669170282400384035000000000000, 0, 0, 0, 0, 0, 0, 0, 4656670507797945593351000000000000, 0, 4656670507797945593351000000000000, 0, 0, 0, 4656669170282400384035000000000000, 0, 237170224088435199231930000000000000, 0, 4656669170282400384035000000000000, 0, 0, 0, 3516415717500000000000000000000000, 0, 3516415717500000000000000000000000, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 8, 0, 3, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 8, 0, 3, 0, 8, 0, 0, 0, 9, 0, 9, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5650331598072, 0, 0, 0, 0, 0, 5369454569515, 0, 5369454569515, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5650331598072, 0, 0, 0, 0, 0, 1438976702855, 0, 1438976702855, 0, 0, 0, 5369454856741, 0, 1438977150563, 0, 5369454856741, 0, 0, 0, 0, 0, 0, 0, 5369454569515, 0, 5369454569515, 0, 0, 0, 5369454856741, 0, 1438977150563, 0, 5369454856741, 0, 0, 0, 5650313070228, 0, 5650313070228, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5650331598071, 0, 0, 0, 0, 0, 5369454569514, 0, 5369454569514, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5650331598071, 0, 0, 0, 0, 0, 1438976702854, 0, 1438976702854, 0, 0, 0, 5369454856740, 0, 1438977150562, 0, 5369454856740, 0, 0, 0, 0, 0, 0, 0, 5369454569514, 0, 5369454569514, 0, 0, 0, 5369454856740, 0, 1438977150562, 0, 5369454856740, 0, 0, 0, 5650313070227, 0, 5650313070227, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def p (w : Fin 2 → CompleteWord 2) : ℚ :=
  (pNumerator w : ℚ) / 1000000000000000000000000000000000000

private def lower (w : Fin 2 → CompleteWord 2) : ℚ :=
  -(lowerMagnitude w : ℚ) / 1000000000000

private def upper (w : Fin 2 → CompleteWord 2) : ℚ :=
  -(upperMagnitude w : ℚ) / 1000000000000

private theorem p_nonneg : ∀ w, 0 ≤ p w := by decide +kernel

private theorem log_bounds (w : Fin 2 → CompleteWord 2) (hp : 0 < p w) :
    (lower w : ℝ) ≤ Real.log (p w : ℝ) ∧
      Real.log (p w : ℝ) ≤ (upper w : ℝ) := by
  apply mme_rational_log_series_certificate (p w) hp (logScale w) 16
  all_goals revert w; decide +kernel

/-- A certified entropy lower bound for an actual pooled parent distribution,
including its owner, parent grade, regional orientation, and retained mode. -/
theorem solution :
    (1644635241 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 1)
        (size 1 1) (splitCount 1 1) (integerProfile 1 1 1) 149) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 1 1 149 c : ℚ) *
        (((integerProfile 1 1 1) ⟨149, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 1 1 1) ⟨149, c⟩ v : ℕ)) *
        (((integerProfile 1 1 1) ⟨149, complement (parent_total 1 149) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 1 1 1) ⟨149, complement (parent_total 1 149) c⟩ v : ℕ))) /
      (size 1 1 149 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 1) (size 1 1)
        (splitCount 1 1) (integerProfile 1 1 1) 149 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1644635241 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  exact h


#print axioms solution
