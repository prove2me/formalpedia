-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.exists_bin_offset
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:51.576369+00:00
-- url     : https://prove2.me/submissions/ff06936f-5ee9-4a68-b55a-691ed01de58e

import Definitions.hex_ae.hex_3e.Def_CapacityGap_SMFiniteBinOffset
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Randomly shifted unit intervals for a finite family of spectral pairs. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

open MeasureTheory Set





private theorem index_mono (u : ℝ) {x y : ℝ} (h : x ≤ y) :
    binIndex u x ≤ binIndex u y := by
  have hf := Int.floor_mono h
  by_cases eq : ⌊x⌋ = ⌊y⌋
  · have frac : Int.fract x ≤ Int.fract y := by
      have e := congrArg (fun z : ℤ => (z:ℝ)) eq
      linarith only [h, e, Int.floor_add_fract x, Int.floor_add_fract y]
    unfold binIndex
    rw [eq]
    split_ifs <;> first | omega | exact False.elim (by order)
  · unfold binIndex
    split_ifs <;> omega




private theorem index_integrable (x : ℝ) :
    Integrable (fun u => (binIndex u x : ℝ)) Nonadditivity.SMFiniteBin.unitMeasure := by
  classical
  haveI : IsFiniteMeasure Nonadditivity.SMFiniteBin.unitMeasure := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Ioc]
  have h : Integrable (fun u : ℝ => if u ≤ Int.fract x then (1:ℝ) else 0) Nonadditivity.SMFiniteBin.unitMeasure :=
    Integrable.piecewise measurableSet_Iic (integrable_const (1:ℝ)).integrableOn (integrable_const (0:ℝ)).integrableOn
  convert (integrable_const (⌊x⌋ : ℝ)).add h using 1
  ext u
  simp only [Pi.add_apply, binIndex, Int.cast_add]
  split_ifs <;> simp

private theorem integral_index (x : ℝ) : ∫ u, (binIndex u x : ℝ) ∂Nonadditivity.SMFiniteBin.unitMeasure = x := by
  let A := Set.Ioc (0 : ℝ) (Int.fract x)
  have hA : MeasurableSet A := measurableSet_Ioc
  haveI : IsFiniteMeasure Nonadditivity.SMFiniteBin.unitMeasure := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Ioc]
  have sub : A ⊆ Nonadditivity.SMFiniteBin.unitI := Set.Ioc_subset_Ioc_right (Int.fract_lt_one x).le
  have ident : (fun u => (binIndex u x : ℝ)) =ᵐ[Nonadditivity.SMFiniteBin.unitMeasure]
      fun u => (⌊x⌋:ℝ) + A.indicator (fun _ => (1:ℝ)) u := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
    have hu₀ : 0 < u := hu.1
    simp only [binIndex, Int.cast_add, A, Set.indicator, Set.mem_Ioc, hu₀, true_and]
    split_ifs <;> simp
  rw [integral_congr_ae ident, integral_add (integrable_const _) ((integrable_const 1).indicator hA),
    integral_const, integral_indicator hA, setIntegral_const]
  simp [Measure.real, Measure.restrict_apply, hA, Real.volume_Ioc,
    inter_eq_left.mpr sub, A, Int.fract_nonneg, Int.floor_add_fract]



private theorem miss_integrable (x y : ℝ) : Integrable (Nonadditivity.SMFiniteBin.miss x y) Nonadditivity.SMFiniteBin.unitMeasure := by
  classical
  haveI : IsFiniteMeasure Nonadditivity.SMFiniteBin.unitMeasure := by
    constructor
    simp [Measure.restrict_apply, Real.volume_Ioc]
  have mi (x : ℝ) : Measurable (fun u => binIndex u x) :=
    measurable_const.add (measurable_const.ite measurableSet_Iic measurable_const)
  let A := {u : ℝ | binIndex u x = binIndex u y}
  have hA : MeasurableSet A := measurableSet_eq_fun (mi x) (mi y)
  have h := Integrable.piecewise hA (integrable_const (μ:=Nonadditivity.SMFiniteBin.unitMeasure) (0:ℝ)).integrableOn
    (integrable_const (1:ℝ)).integrableOn
  apply h.congr (Filter.Eventually.of_forall fun u => ?_)
  by_cases e : binIndex u x = binIndex u y <;> simp [Nonadditivity.SMFiniteBin.miss, A, e, Set.piecewise]

private theorem miss_mean_le {x y : ℝ} : ∫ u, Nonadditivity.SMFiniteBin.miss x y u ∂Nonadditivity.SMFiniteBin.unitMeasure ≤ min |x-y| 1 := by
  have one : (∫ _u, (1:ℝ) ∂Nonadditivity.SMFiniteBin.unitMeasure) = 1 := by
    simp [Measure.real, Measure.restrict_apply, Real.volume_Ioc]
  have ordered (x y : ℝ) (h : x ≤ y) : ∫ u, Nonadditivity.SMFiniteBin.miss x y u ∂Nonadditivity.SMFiniteBin.unitMeasure ≤ y-x := by
    have point (u : ℝ) : Nonadditivity.SMFiniteBin.miss x y u ≤ (binIndex u y : ℝ) - (binIndex u x : ℝ) := by
      have mono := index_mono u h
      unfold Nonadditivity.SMFiniteBin.miss
      split_ifs with eq
      · rw [eq, sub_self]
      · exact_mod_cast (by omega : 1 ≤ binIndex u y - binIndex u x)
    have bound := integral_mono (miss_integrable x y) ((index_integrable y).sub (index_integrable x)) point
    simp only [Pi.sub_apply] at bound
    rwa [integral_sub (index_integrable y) (index_integrable x), integral_index, integral_index] at bound
  refine le_min ?_ ((integral_mono (miss_integrable x y) (integrable_const 1) (fun _ => by unfold Nonadditivity.SMFiniteBin.miss; split_ifs <;> norm_num)).trans_eq one)
  rcases le_total x y with h|h
  · simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using ordered x y h
  · have flip : Nonadditivity.SMFiniteBin.miss x y = Nonadditivity.SMFiniteBin.miss y x := by funext u; simp [Nonadditivity.SMFiniteBin.miss, eq_comm]
    simpa only [flip, abs_of_nonneg (sub_nonneg.mpr h)] using ordered y x h



end Nonadditivity.SMFiniteBin

end

/-! Randomly shifted unit intervals for a finite family of spectral pairs. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin

open MeasureTheory Set

theorem solution {I : Type*} [Fintype I] (w x y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑ i, w i * (if binIndex u (x i) = binIndex u (y i) then 0 else 1)) ≤
        ∑ i, w i * min |x i-y i| 1 := by
  let f := fun u => ∑ i, w i * Nonadditivity.SMFiniteBin.miss (x i) (y i) u
  have hi (i : I) : Integrable (fun u => w i * Nonadditivity.SMFiniteBin.miss (x i) (y i) u) Nonadditivity.SMFiniteBin.unitMeasure :=
    (miss_integrable _ _).const_mul _
  have vol : volume Nonadditivity.SMFiniteBin.unitI = 1 := by simp [Real.volume_Ioc]
  obtain ⟨u, hu, h⟩ := exists_le_setAverage (μ:=volume) (s:=Nonadditivity.SMFiniteBin.unitI) (f:=f)
    (by simp [vol]) (by simp [vol]) (integrable_finsetSum _ (fun i _ => hi i))
  refine ⟨u, hu, h.trans ?_⟩
  rw [average_eq, Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, vol]
  simp only [ENNReal.toReal_one, inv_one, one_smul, f, integral_finsetSum _ (fun i _ => hi i),
    integral_const_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left miss_mean_le (hw i)
