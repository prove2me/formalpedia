-- Prove2me | solution 1 for Nonadditivity.MaskCounts.tail
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:18:49.711039+00:00
-- url     : https://prove2.me/submissions/665e5fe3-8a98-44ee-9f7b-ef6931446cbc

import Definitions.hex_98.hex_f6.Def_CapacityGap_MaskCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool






theorem one (v : ℝ) (i : Fin m) : mean (indicator i) v = v := by
  simpa [mean,bit,indicator] using Tilt.supportSurvival v ({i}:Finset (Fin m))

theorem two (v : ℝ) (i j : Fin m) (h : i ≠ j) :
    mean (fun b => indicator i b*indicator j b) v = v^2 := by
  have q := Tilt.supportSurvival v ({i,j}:Finset (Fin m))
  rw [Finset.card_pair h] at q
  rw [← q]
  apply sum_congr rfl
  intro b _
  cases hi : b i <;> cases hj : b j <;> simp [indicator,hi,hj,bit]





theorem variance (v : ℝ) : mean (fun b : Mask => (count b-(m:ℝ)*v)^2) v = m*v*(1-v) := by
  have centered (b : Mask) : count b-(m:ℝ)*v = ∑ i, (indicator i b-v) := by
    simp [count,sum_sub_distrib]
  have cross (i j : Fin m) : mean (fun b => (indicator i b-v)*(indicator j b-v)) v =
      if i=j then v*(1-v) else 0 := by
    have expand (b : Mask) : (indicator i b-v)*(indicator j b-v) =
        indicator i b*indicator j b-indicator i b*v-indicator j b*v+v^2 := by ring
    simp only [mean,expand,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← mul_assoc,← Finset.sum_mul,normalized,one_mul]
    have a := one v i
    have c := one v j
    unfold mean at a c
    by_cases eq : i=j
    · subst j
      have idem (b : Mask) : (∏ t,bit v (b t))*indicator i b*indicator i b =
          (∏ t,bit v (b t))*indicator i b := by cases hi : b i <;> simp [indicator,hi]
      simp only [idem,a,if_true]; ring
    · have pair := two v i j eq
      unfold mean at pair
      simp only [← mul_assoc] at pair
      rw [if_neg eq,pair,a,c]
      ring
  have expand (b : Mask) : (count b-(m:ℝ)*v)^2 =
      ∑ i, ∑ j, (indicator i b-v)*(indicator j b-v) := by
    rw [centered,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  unfold mean
  simp only [expand,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f := fun b j =>
    (∏ i,bit v (b i))*((indicator _ b-v)*(indicator j b-v)))]
  change (∑ i : Fin m, ∑ j, mean (fun b => (indicator i b-v)*(indicator j b-v)) v) = _
  simp [cross,mul_assoc]



end Nonadditivity.MaskCounts

end

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/

open Nonadditivity
open Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem solution {v a : ℝ} (hv : v∈Set.Icc 0 1) (ha : 0<a) :
    a^2 * mean (fun b : Mask => if a ≤ |count b-(m:ℝ)*v| then 1 else 0) v ≤ m*v*(1-v) := by
  rw [← variance v]
  unfold mean
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  have w : 0 ≤ ∏ i, bit v (b i) := prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2]
  dsimp only
  by_cases large : a ≤ |count b-(m:ℝ)*v|
  · rw [if_pos large,mul_one,mul_comm]
    apply mul_le_mul_of_nonneg_left _ w
    have pow := pow_le_pow_left₀ ha.le large 2
    simpa using pow
  · simp [large,mul_nonneg w (sq_nonneg _)]
