-- Prove2me | solution 1 for mme_released_joint_owner5_cell13_region1_mode2_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T19:02:08.387086+00:00
-- url     : https://prove2.me/submissions/2b05f3f3-03c1-409c-b0a3-50e83d4ff7b1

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
  ([0, 0, 0, 0, 0, 0, 0, 0, 325644323000000000000000000000000, 0, 0, 0, 0, 0, 19416156921000000000000000000000000, 0, 19416156921000000000000000000000000, 0, 0, 0, 25445151996100619447016640022427, 0, 20258703282662249026824966719955146, 0, 25445151996100619447016640022427, 0, 0, 0, 0, 0, 0, 0, 19416156921000000000000000000000000, 0, 19416156921000000000000000000000000, 0, 0, 0, 20258702700472985433824966719955146, 0, 762882857468745128600912066560089708, 0, 20258702700472985433824966719955146, 0, 0, 0, 19416157020500000000000000000000000, 0, 19416157020500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 25445151996100619447016640022427, 0, 20258703282662249026824966719955146, 0, 25445151996100619447016640022427, 0, 0, 0, 19416157020500000000000000000000000, 0, 19416157020500000000000000000000000, 0, 0, 0, 0, 0, 325649868000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 16, 0, 6, 0, 16, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 16, 0, 6, 0, 16, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8029704805951, 0, 0, 0, 0, 0, 3941649728545, 0, 3941649728545, 0, 0, 0, 10578985324426, 0, 3899170786028, 0, 10578985324426, 0, 0, 0, 0, 0, 0, 0, 3941649728545, 0, 3941649728545, 0, 0, 0, 3899170814765, 0, 270650788359, 0, 3899170814765, 0, 0, 0, 3941649723421, 0, 3941649723421, 0, 0, 0, 0, 0, 0, 0, 10578985324426, 0, 3899170786028, 0, 10578985324426, 0, 0, 0, 3941649723421, 0, 3941649723421, 0, 0, 0, 0, 0, 8029687778316, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8029704805950, 0, 0, 0, 0, 0, 3941649728544, 0, 3941649728544, 0, 0, 0, 10578985324425, 0, 3899170786027, 0, 10578985324425, 0, 0, 0, 0, 0, 0, 0, 3941649728544, 0, 3941649728544, 0, 0, 0, 3899170814764, 0, 270650788358, 0, 3899170814764, 0, 0, 0, 3941649723420, 0, 3941649723420, 0, 0, 0, 0, 0, 0, 0, 10578985324425, 0, 3899170786027, 0, 10578985324425, 0, 0, 0, 3941649723420, 0, 3941649723420, 0, 0, 0, 0, 0, 8029687778315, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1141003367 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 1)
        (size 1 1) (splitCount 1 1) (integerProfile 1 1 2) 238) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 1 1 238 c : ℚ) *
        (((integerProfile 1 1 2) ⟨238, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 1 1 2) ⟨238, c⟩ v : ℕ)) *
        (((integerProfile 1 1 2) ⟨238, complement (parent_total 1 238) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 1 1 2) ⟨238, complement (parent_total 1 238) c⟩ v : ℕ))) /
      (size 1 1 238 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 1) (size 1 1)
        (splitCount 1 1) (integerProfile 1 1 2) 238 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1141003367 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  exact h


#print axioms solution
