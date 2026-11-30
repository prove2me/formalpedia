-- Prove2me | solution 1 for mme_released_joint_owner5_cell28_region1_mode1_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T18:09:53.384096+00:00
-- url     : https://prove2.me/submissions/19b4fd77-2f23-4aba-b652-82bbeda70e5a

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
  ([0, 0, 0, 0, 0, 6475202542500000000000000000000000, 0, 6475202542500000000000000000000000, 0, 0, 0, 10735188421687640348076000000000000, 0, 222054392813624719303848000000000000, 0, 10735188421687640348076000000000000, 0, 0, 0, 10735195643562944971989000000000000, 0, 10735195643562944971989000000000000, 0, 0, 0, 0, 0, 0, 0, 10735188421687640348076000000000000, 0, 222054392813624719303848000000000000, 0, 10735188421687640348076000000000000, 0, 0, 0, 222054598323874110056022000000000000, 0, 222054598323874110056022000000000000, 0, 0, 0, 0, 0, 6475038189500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10735195643562944971989000000000000, 0, 10735195643562944971989000000000000, 0, 0, 0, 0, 0, 6475038189500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 8, 0, 8, 0, 0, 0, 7, 0, 3, 0, 7, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 3, 0, 7, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 7, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 5039775391191, 0, 5039775391191, 0, 0, 0, 4534228295716, 0, 1504832914447, 0, 4534228295716, 0, 0, 0, 4534227622987, 0, 4534227622987, 0, 0, 0, 0, 0, 0, 0, 4534228295716, 0, 1504832914447, 0, 4534228295716, 0, 0, 0, 1504831988952, 0, 1504831988952, 0, 0, 0, 0, 0, 5039800773422, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4534227622987, 0, 4534227622987, 0, 0, 0, 0, 0, 5039800773422, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 5039775391190, 0, 5039775391190, 0, 0, 0, 4534228295715, 0, 1504832914446, 0, 4534228295715, 0, 0, 0, 4534227622986, 0, 4534227622986, 0, 0, 0, 0, 0, 0, 0, 4534228295715, 0, 1504832914446, 0, 4534228295715, 0, 0, 0, 1504831988951, 0, 1504831988951, 0, 0, 0, 0, 0, 5039800773421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4534227622986, 0, 4534227622986, 0, 0, 0, 0, 0, 5039800773421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1856558644 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 1)
        (size 1 1) (splitCount 1 1) (integerProfile 1 1 1) 253) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 1 1 253 c : ℚ) *
        (((integerProfile 1 1 1) ⟨253, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 1 1 1) ⟨253, c⟩ v : ℕ)) *
        (((integerProfile 1 1 1) ⟨253, complement (parent_total 1 253) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 1 1 1) ⟨253, complement (parent_total 1 253) c⟩ v : ℕ))) /
      (size 1 1 253 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 1) (size 1 1)
        (splitCount 1 1) (integerProfile 1 1 1) 253 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1856558644 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  convert h using 1
  norm_num


#print axioms solution
