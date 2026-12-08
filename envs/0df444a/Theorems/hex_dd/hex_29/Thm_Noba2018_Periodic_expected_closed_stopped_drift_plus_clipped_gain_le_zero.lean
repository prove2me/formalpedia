-- Prove2me | Theorems.hex_dd.hex_29.Thm_Noba2018_Periodic_expected_closed_stopped_drift_plus_clipped_gain_le_zero
-- name    : Noba2018.Periodic.expected_closed_stopped_drift_plus_clipped_gain_le_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:28:01.553987+00:00
-- url     : https://prove2.me/theorems/dd29f5c7-3160-5764-8700-5fb71896af7d
-- title:
--   Expected closed stopped drift plus clipped gain le zero
-- statement:
--   Exact stopped-mesh support for the periodic verification budget.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model


open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem intervention_continuousOn_nonnegative (f : ℝ → ℝ) (hf : Continuous f) :
    ContinuousOn (intervention f) (Ici 0) := by
  let G := fun (x p : ℝ) => p*x+f (x-p*x)-f x
  have hG : Continuous (Function.uncurry G) := by
    change Continuous (fun q : ℝ × ℝ => q.2*q.1+f (q.1-q.2*q.1)-f q.1)
    exact ((continuous_snd.mul continuous_fst).add
      (hf.comp (continuous_fst.sub (continuous_snd.mul continuous_fst)))).sub (hf.comp continuous_fst)
  have hc := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).continuous_sSup (f := G) hG
  apply hc.continuousOn.congr
  intro x hx
  unfold intervention
  congr 1
  ext v
  constructor
  · rintro ⟨l,hl,rfl⟩
    change 0 ≤ x at hx
    by_cases h : x = 0
    · have hL : l = 0 := le_antisymm (h ▸ hl.2) hl.1
      subst x
      subst l
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [G]⟩
    · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
      refine ⟨l/x,⟨div_nonneg hl.1 hp.le,(div_le_one hp).2 hl.2⟩,?_⟩
      simp only [G,div_mul_cancel₀ _ h]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p*x,⟨mul_nonneg hp.1 hx,?_⟩,rfl⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 hx

private theorem clipped_intervention_gain_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0))
    (z v : ℝ) (hz : 0 ≤ z) :
    let l := min (max 0 v) (max 0 z)
    0 ≤ intervention f z ∧ l + f (z-l) - f z ≤ intervention f z := by
  dsimp only
  let g := fun l : ℝ => l + f (z-l) - f z
  have hg : ContinuousOn g (Icc 0 z) := by
    refine (continuousOn_id.add (hf.comp (continuous_const.sub continuous_id).continuousOn ?_)).sub continuousOn_const
    intro l hl
    exact sub_nonneg.mpr hl.2
  have hb : BddAbove {y : ℝ | ∃ l ∈ Icc (0 : ℝ) z, y = l + f (z-l) - f z} := by
    have hc := (isCompact_Icc : IsCompact (Icc (0 : ℝ) z)).image_of_continuousOn hg
    have hi : g '' Icc 0 z = {y : ℝ | ∃ l ∈ Icc (0 : ℝ) z, y = l + f (z-l) - f z} := by
      ext y
      simp only [mem_image,mem_ofPred_eq]
      exact exists_congr fun l => and_congr_right fun _ => eq_comm
    exact hi ▸ hc.bddAbove
  constructor
  · exact le_csSup hb ⟨0,⟨le_rfl,hz⟩,by ring_nf⟩
  · exact le_csSup hb
      ⟨min (max 0 v) (max 0 z),⟨le_min (le_max_left _ _) (le_max_left _ _),
        (min_le_right _ _).trans_eq (max_eq_right hz)⟩,rfl⟩

end Noba2018.Periodic

open Noba2018.Periodic

theorem Noba2018.Periodic.expected_closed_stopped_drift_plus_clipped_gain_le_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (ℝ≥0×Ω)) [IsFiniteMeasure μ]
    (θ : Ω → ℝ≥0) (V A : ℝ≥0 → Ω → ℝ)
    (q r R : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (f G : ℝ → ℝ) (hf : Continuous f) (hG : ContinuousOn G (Icc 0 R))
    (hfB : ∀ᵐ p ∂μ, p.1 ≤ θ p.2 → V p.1 p.2 ∈ Icc 0 R)
    (hHJB : ∀ x ∈ Icc 0 R, G x+r*intervention f x ≤ 0)
    (hDm : AEStronglyMeasurable (fun p : ℝ≥0×Ω =>
      if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0) μ)
    (hBm : AEStronglyMeasurable (fun p : ℝ≥0×Ω =>
      let z := V p.1 p.2
      let l := min (max 0 (A p.1 p.2)) (max 0 z)
      if p.1 ≤ θ p.2 then max 0 (Real.exp (-q*(p.1 : ℝ))*(l+f (z-l)-f z)) else 0) μ) :
    let D := fun p : ℝ≥0×Ω => if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0
    let B := fun p : ℝ≥0×Ω =>
      let z := V p.1 p.2
      let l := min (max 0 (A p.1 p.2)) (max 0 z)
      if p.1 ≤ θ p.2 then max 0 (Real.exp (-q*(p.1 : ℝ))*(l+f (z-l)-f z)) else 0
    Integrable D μ ∧ Integrable B μ ∧ (∀ᵐ p ∂μ, 0 ≤ B p) ∧
      (∫ p, D p ∂μ)+r*(∫ p, B p ∂μ) ≤ 0 := by sorry
