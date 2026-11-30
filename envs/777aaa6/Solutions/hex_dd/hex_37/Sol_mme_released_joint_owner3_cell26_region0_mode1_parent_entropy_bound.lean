-- Prove2me | solution 1 for mme_released_joint_owner3_cell26_region0_mode1_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T10:03:41.762976+00:00
-- url     : https://prove2.me/submissions/b430eeda-a6ce-458d-8753-d5a797808899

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
  ([0, 0, 0, 0, 0, 6581165715500000000000000000000000, 0, 6581165715500000000000000000000000, 0, 0, 0, 5585193613334570230236500000000000, 0, 232248440775330859539527000000000000, 0, 5585193613334570230236500000000000, 0, 0, 0, 5585193943930366193107000000000000, 0, 5585193943930366193107000000000000, 0, 0, 0, 0, 0, 0, 0, 5585193613334570230236500000000000, 0, 232248440775330859539527000000000000, 0, 5585193613334570230236500000000000, 0, 0, 0, 232248410393139267613786000000000000, 0, 232248410393139267613786000000000000, 0, 0, 0, 0, 0, 6581208001500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5585193943930366193107000000000000, 0, 5585193943930366193107000000000000, 0, 0, 0, 0, 0, 6581208001500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 8, 0, 3, 0, 8, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 8, 0, 3, 0, 8, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 5023543388926, 0, 5023543388926, 0, 0, 0, 5187636180395, 0, 1459947614873, 0, 5187636180395, 0, 0, 0, 5187636121204, 0, 5187636121204, 0, 0, 0, 0, 0, 0, 0, 5187636180395, 0, 1459947614873, 0, 5187636180395, 0, 0, 0, 1459947745690, 0, 1459947745690, 0, 0, 0, 0, 0, 5023536963641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5187636121204, 0, 5187636121204, 0, 0, 0, 0, 0, 5023536963641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 5023543388925, 0, 5023543388925, 0, 0, 0, 5187636180394, 0, 1459947614872, 0, 5187636180394, 0, 0, 0, 5187636121203, 0, 5187636121203, 0, 0, 0, 0, 0, 0, 0, 5187636180394, 0, 1459947614872, 0, 5187636180394, 0, 0, 0, 1459947745689, 0, 1459947745689, 0, 0, 0, 0, 0, 5023536963640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5187636121203, 0, 5187636121203, 0, 0, 0, 0, 0, 5023536963640, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1720317252 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 0)
        (size 0 1) (splitCount 0 1) (integerProfile 0 1 1) 161) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 0 1 161 c : ℚ) *
        (((integerProfile 0 1 1) ⟨161, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 0 1 1) ⟨161, c⟩ v : ℕ)) *
        (((integerProfile 0 1 1) ⟨161, complement (parent_total 0 161) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 0 1 1) ⟨161, complement (parent_total 0 161) c⟩ v : ℕ))) /
      (size 0 1 161 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 0) (size 0 1)
        (splitCount 0 1) (integerProfile 0 1 1) 161 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1720317252 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  convert h using 1
  norm_num


#print axioms solution
