-- Prove2me | solution 1 for mme_released_joint_owner2_cell31_region1_mode2_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T18:44:23.040352+00:00
-- url     : https://prove2.me/submissions/f88356b5-3e66-42e1-ae41-f1b3f1e89e3a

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
  ([0, 0, 0, 0, 0, 0, 0, 0, 328657955000000000000000000000000, 0, 0, 0, 0, 0, 20135658031250000000000000000000000, 0, 20135658031250000000000000000000000, 0, 0, 0, 40593873006615136657875936319368, 0, 20532990046845347763424248127361264, 0, 40593873006615136657875936319368, 0, 0, 0, 0, 0, 0, 0, 20135658031250000000000000000000000, 0, 20135658031250000000000000000000000, 0, 0, 0, 20532980975317597287646248127361264, 0, 755963013062647649351227503745277472, 0, 20532980975317597287646248127361264, 0, 0, 0, 20135670515000000000000000000000000, 0, 20135670515000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 40593873006615136657875936319368, 0, 20532990046845347763424248127361264, 0, 40593873006615136657875936319368, 0, 0, 0, 20135670515000000000000000000000000, 0, 20135670515000000000000000000000000, 0, 0, 0, 0, 0, 328697261000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 15, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 15, 0, 6, 0, 15, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8020492998467, 0, 0, 0, 0, 0, 3905263004247, 0, 3905263004247, 0, 0, 0, 10111893413912, 0, 3885722415749, 0, 10111893413912, 0, 0, 0, 0, 0, 0, 0, 3905263004247, 0, 3905263004247, 0, 0, 0, 3885722857551, 0, 279762828520, 0, 3885722857551, 0, 0, 0, 3905262384265, 0, 3905262384265, 0, 0, 0, 0, 0, 0, 0, 10111893413912, 0, 3885722415749, 0, 10111893413912, 0, 0, 0, 3905262384265, 0, 3905262384265, 0, 0, 0, 0, 0, 8020373410156, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8020492998466, 0, 0, 0, 0, 0, 3905263004246, 0, 3905263004246, 0, 0, 0, 10111893413911, 0, 3885722415748, 0, 10111893413911, 0, 0, 0, 0, 0, 0, 0, 3905263004246, 0, 3905263004246, 0, 0, 0, 3885722857550, 0, 279762828519, 0, 3885722857550, 0, 0, 0, 3905262384264, 0, 3905262384264, 0, 0, 0, 0, 0, 0, 0, 10111893413911, 0, 3885722415748, 0, 10111893413911, 0, 0, 0, 3905262384264, 0, 3905262384264, 0, 0, 0, 0, 0, 8020373410155, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1166626962 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 1)
        (size 1 1) (splitCount 1 1) (integerProfile 1 1 2) 121) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 1 1 121 c : ℚ) *
        (((integerProfile 1 1 2) ⟨121, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 1 1 2) ⟨121, c⟩ v : ℕ)) *
        (((integerProfile 1 1 2) ⟨121, complement (parent_total 1 121) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 1 1 2) ⟨121, complement (parent_total 1 121) c⟩ v : ℕ))) /
      (size 1 1 121 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 1) (size 1 1)
        (splitCount 1 1) (integerProfile 1 1 2) 121 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1166626962 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  convert h using 1
  norm_num


#print axioms solution
