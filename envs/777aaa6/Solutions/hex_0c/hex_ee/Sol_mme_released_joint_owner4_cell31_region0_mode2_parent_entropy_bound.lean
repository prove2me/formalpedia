-- Prove2me | solution 1 for mme_released_joint_owner4_cell31_region0_mode2_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T13:01:20.909039+00:00
-- url     : https://prove2.me/submissions/bfd92566-4e2b-481d-a234-ee37eb6434f5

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
  ([0, 0, 0, 0, 0, 0, 0, 0, 328608213000000000000000000000000, 0, 0, 0, 0, 0, 20135207342000000000000000000000000, 0, 20135207342000000000000000000000000, 0, 0, 0, 40594228046440645436924368057620, 0, 20533668759675956212436151263884760, 0, 40594228046440645436924368057620, 0, 0, 0, 0, 0, 0, 0, 20135207342000000000000000000000000, 0, 20135207342000000000000000000000000, 0, 0, 0, 20533670784926891242689151263884760, 0, 755964082509608542508001697472230480, 0, 20533670784926891242689151263884760, 0, 0, 0, 20135204152250000000000000000000000, 0, 20135204152250000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 40594228046440645436924368057620, 0, 20533668759675956212436151263884760, 0, 40594228046440645436924368057620, 0, 0, 0, 20135204152250000000000000000000000, 0, 20135204152250000000000000000000000, 0, 0, 0, 0, 0, 328607299000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 15, 0, 6, 0, 15, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 15, 0, 6, 0, 15, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8020644358760, 0, 0, 0, 0, 0, 3905285387141, 0, 3905285387141, 0, 0, 0, 10111884667808, 0, 3885689361546, 0, 10111884667808, 0, 0, 0, 0, 0, 0, 0, 3905285387141, 0, 3905285387141, 0, 0, 0, 3885689262915, 0, 279761413840, 0, 3885689262915, 0, 0, 0, 3905285545558, 0, 3905285545558, 0, 0, 0, 0, 0, 0, 0, 10111884667808, 0, 3885689361546, 0, 10111884667808, 0, 0, 0, 3905285545558, 0, 3905285545558, 0, 0, 0, 0, 0, 8020647140192, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8020644358759, 0, 0, 0, 0, 0, 3905285387140, 0, 3905285387140, 0, 0, 0, 10111884667806, 0, 3885689361545, 0, 10111884667806, 0, 0, 0, 0, 0, 0, 0, 3905285387140, 0, 3905285387140, 0, 0, 0, 3885689262914, 0, 279761413839, 0, 3885689262914, 0, 0, 0, 3905285545557, 0, 3905285545557, 0, 0, 0, 0, 0, 0, 0, 10111884667806, 0, 3885689361545, 0, 10111884667806, 0, 0, 0, 3905285545557, 0, 3905285545557, 0, 0, 0, 0, 0, 8020647140191, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1166622465 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 0)
        (size 0 1) (splitCount 0 1) (integerProfile 0 1 2) 211) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 0 1 211 c : ℚ) *
        (((integerProfile 0 1 2) ⟨211, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 0 1 2) ⟨211, c⟩ v : ℕ)) *
        (((integerProfile 0 1 2) ⟨211, complement (parent_total 0 211) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 0 1 2) ⟨211, complement (parent_total 0 211) c⟩ v : ℕ))) /
      (size 0 1 211 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 0) (size 0 1)
        (splitCount 0 1) (integerProfile 0 1 2) 211 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1166622465 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  convert h using 1
  norm_num


#print axioms solution
