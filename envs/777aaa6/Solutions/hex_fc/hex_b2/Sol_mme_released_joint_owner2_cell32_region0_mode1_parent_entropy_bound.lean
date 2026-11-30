-- Prove2me | solution 1 for mme_released_joint_owner2_cell32_region0_mode1_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T09:58:06.370751+00:00
-- url     : https://prove2.me/submissions/e8fea547-f111-4715-8dd2-3b80539a3d63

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
  ([0, 0, 0, 0, 0, 0, 0, 0, 335731975000000000000000000000000, 0, 0, 0, 0, 0, 19796595867000000000000000000000000, 0, 19796595867000000000000000000000000, 0, 0, 0, 689724330190322521950905977879226, 0, 20650884117954163055179188044241548, 0, 689724330190322521950905977879226, 0, 0, 0, 0, 0, 0, 0, 19796595867000000000000000000000000, 0, 19796595867000000000000000000000000, 0, 0, 0, 20650884147523066657354188044241548, 0, 755593333525284250487129623911516904, 0, 20650884147523066657354188044241548, 0, 0, 0, 19796591868500000000000000000000000, 0, 19796591868500000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 689724330190322521950905977879226, 0, 20650884117954163055179188044241548, 0, 689724330190322521950905977879226, 0, 0, 0, 19796591868500000000000000000000000, 0, 19796591868500000000000000000000000, 0, 0, 0, 0, 0, 335749706000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 11, 0, 6, 0, 11, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 11, 0, 6, 0, 11, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 7999197409781, 0, 0, 0, 0, 0, 3922245281972, 0, 3922245281972, 0, 0, 0, 7279218561667, 0, 3879997146063, 0, 7279218561667, 0, 0, 0, 0, 0, 0, 0, 3922245281972, 0, 3922245281972, 0, 0, 0, 3879997144631, 0, 280251966151, 0, 3879997144631, 0, 0, 0, 3922245483951, 0, 3922245483951, 0, 0, 0, 0, 0, 0, 0, 7279218561667, 0, 3879997146063, 0, 7279218561667, 0, 0, 0, 3922245483951, 0, 3922245483951, 0, 0, 0, 0, 0, 7999144598213, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 7999197409780, 0, 0, 0, 0, 0, 3922245281971, 0, 3922245281971, 0, 0, 0, 7279218561666, 0, 3879997146062, 0, 7279218561666, 0, 0, 0, 0, 0, 0, 0, 3922245281971, 0, 3922245281971, 0, 0, 0, 3879997144630, 0, 280251966150, 0, 3879997144630, 0, 0, 0, 3922245483950, 0, 3922245483950, 0, 0, 0, 0, 0, 0, 0, 7279218561666, 0, 3879997146062, 0, 7279218561666, 0, 0, 0, 3922245483950, 0, 3922245483950, 0, 0, 0, 0, 0, 7999144598212, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1178888707 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 0)
        (size 0 1) (splitCount 0 1) (integerProfile 0 1 1) 122) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 0 1 122 c : ℚ) *
        (((integerProfile 0 1 1) ⟨122, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 0 1 1) ⟨122, c⟩ v : ℕ)) *
        (((integerProfile 0 1 1) ⟨122, complement (parent_total 0 122) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 0 1 1) ⟨122, complement (parent_total 0 122) c⟩ v : ℕ))) /
      (size 0 1 122 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 0) (size 0 1)
        (splitCount 0 1) (integerProfile 0 1 1) 122 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1178888707 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  exact h


#print axioms solution
