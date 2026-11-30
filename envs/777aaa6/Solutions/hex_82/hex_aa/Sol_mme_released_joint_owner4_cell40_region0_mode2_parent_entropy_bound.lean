-- Prove2me | solution 1 for mme_released_joint_owner4_cell40_region0_mode2_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T13:06:20.147373+00:00
-- url     : https://prove2.me/submissions/3377a478-12f1-4d94-868e-5394c6299bc1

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
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2505976078526511220476000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113887713254946977559048000000000000, 0, 0, 0, 0, 0, 190556499131750000000000000000000000, 0, 190556499131750000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2505976078526511220476000000000000, 0, 0, 0, 0, 0, 190556499131750000000000000000000000, 0, 190556499131750000000000000000000000, 0, 0, 0, 2505442269322603748403000000000000, 0, 113863453522354792503194000000000000, 0, 2505442269322603748403000000000000, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 9, 0, 4, 0, 9, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5989076968234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2172542287439, 0, 0, 0, 0, 0, 1657806545019, 0, 1657806545019, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5989076968234, 0, 0, 0, 0, 0, 1657806545019, 0, 1657806545019, 0, 0, 0, 5989290005410, 0, 2172755324615, 0, 5989290005410, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5989076968233, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2172542287438, 0, 0, 0, 0, 0, 1657806545018, 0, 1657806545018, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5989076968233, 0, 0, 0, 0, 0, 1657806545018, 0, 1657806545018, 0, 0, 0, 5989290005409, 0, 2172755324614, 0, 5989290005409, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1818475151 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 0)
        (size 0 1) (splitCount 0 1) (integerProfile 0 1 2) 220) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 0 1 220 c : ℚ) *
        (((integerProfile 0 1 2) ⟨220, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 0 1 2) ⟨220, c⟩ v : ℕ)) *
        (((integerProfile 0 1 2) ⟨220, complement (parent_total 0 220) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 0 1 2) ⟨220, complement (parent_total 0 220) c⟩ v : ℕ))) /
      (size 0 1 220 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 0) (size 0 1)
        (splitCount 0 1) (integerProfile 0 1 2) 220 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1818475151 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  exact h


#print axioms solution
