-- Prove2me | solution 1 for mme_released_joint_owner4_cell25_region1_mode2_parent_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Robertboy18
-- created : 2026-09-24T18:57:48.440318+00:00
-- url     : https://prove2.me/submissions/44fbd195-ac28-477e-9dc8-5201b8a4bd88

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
  ([0, 0, 0, 0, 0, 0, 0, 0, 328133964000000000000000000000000, 0, 0, 0, 0, 0, 18404457407750000000000000000000000, 0, 18404457407750000000000000000000000, 0, 0, 0, 10699883069682820362472860292248, 0, 19708906743337256226733054279415504, 0, 10699883069682820362472860292248, 0, 0, 0, 0, 0, 0, 0, 18404457407750000000000000000000000, 0, 18404457407750000000000000000000000, 0, 0, 0, 19708893170963664544969054279415504, 0, 773229571463119427175145891441168992, 0, 19708893170963664544969054279415504, 0, 0, 0, 18404469795750000000000000000000000, 0, 18404469795750000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 10699883069682820362472860292248, 0, 19708906743337256226733054279415504, 0, 10699883069682820362472860292248, 0, 0, 0, 18404469795750000000000000000000000, 0, 18404469795750000000000000000000000, 0, 0, 0, 0, 0, 328186398000000000000000000000000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def logScale (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 17, 0, 6, 0, 17, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 6, 0, 1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 17, 0, 6, 0, 17, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def lowerMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8022088606135, 0, 0, 0, 0, 0, 3995162393284, 0, 3995162393284, 0, 0, 0, 11445277744624, 0, 3926684626463, 0, 11445277744624, 0, 0, 0, 0, 0, 0, 0, 3995162393284, 0, 3995162393284, 0, 0, 0, 3926685315104, 0, 257179286825, 0, 3926685315104, 0, 0, 0, 3995161720187, 0, 3995161720187, 0, 0, 0, 0, 0, 0, 0, 11445277744624, 0, 3926684626463, 0, 11445277744624, 0, 0, 0, 3995161720187, 0, 3995161720187, 0, 0, 0, 0, 0, 8021928824409, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

private def upperMagnitude (w : Fin 2 → CompleteWord 2) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 8022088606134, 0, 0, 0, 0, 0, 3995162393283, 0, 3995162393283, 0, 0, 0, 11445277744623, 0, 3926684626462, 0, 11445277744623, 0, 0, 0, 0, 0, 0, 0, 3995162393283, 0, 3995162393283, 0, 0, 0, 3926685315103, 0, 257179286824, 0, 3926685315103, 0, 0, 0, 3995161720186, 0, 3995161720186, 0, 0, 0, 0, 0, 0, 0, 11445277744623, 0, 3926684626462, 0, 11445277744623, 0, 0, 0, 3995161720186, 0, 3995161720186, 0, 0, 0, 0, 0, 8021928824408, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).getD (wordIndex w) 0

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
    (1102406572 / 1000000000 : ℝ) ≤
      entropy (RegionRealization.parentMixture (parent_total 1)
        (size 1 1) (splitCount 1 1) (integerProfile 1 1 2) 205) := by
  have hid : ∀ w, p w = (∑ c, (splitCount 1 1 205 c : ℚ) *
        (((integerProfile 1 1 2) ⟨205, c⟩ (w 0) : ℚ) / (∑ v, (integerProfile 1 1 2) ⟨205, c⟩ v : ℕ)) *
        (((integerProfile 1 1 2) ⟨205, complement (parent_total 1 205) c⟩ (w 1) : ℚ) /
          (∑ v, (integerProfile 1 1 2) ⟨205, complement (parent_total 1 205) c⟩ v : ℕ))) /
      (size 1 1 205 : ℚ) := by
    decide +kernel
  have he : (fun w => (p w : ℝ)) =
      RegionRealization.parentMixture (parent_total 1) (size 1 1)
        (splitCount 1 1) (integerProfile 1 1 2) 205 := by
    funext w
    rw [mme_parent_mixture_rational_identity]
    exact_mod_cast hid w
  have hc : (1102406572 / 1000000000 : ℚ) ≤ -(∑ w, p w * upper w) := by
    decide +kernel
  have h := ((Rat.cast_le (K := ℝ)).2 hc).trans
    (mme_rational_entropy_log_bounds p p_nonneg lower upper log_bounds).1
  rw [he] at h
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] at h
  convert h using 1
  norm_num


#print axioms solution
