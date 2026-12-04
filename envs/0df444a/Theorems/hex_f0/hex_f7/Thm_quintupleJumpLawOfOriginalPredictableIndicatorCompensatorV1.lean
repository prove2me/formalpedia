-- Prove2me | Theorems.hex_f0.hex_f7.Thm_quintupleJumpLawOfOriginalPredictableIndicatorCompensatorV1
-- name    : quintupleJumpLawOfOriginalPredictableIndicatorCompensatorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:49:30.232693+00:00
-- url     : https://prove2.me/theorems/f0f7eea7-acb3-5e8d-a76d-79ec814af793
-- title:
--   Exact quintuple law from the intrinsic predictable compensator
-- statement:
--   The exact five-coordinate first-passage rectangle identity follows from a predictable compensator for the original path jump measure with predictable strict-prefix contact, high and left path limits. No smoothness or Borel set approximation is imposed.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_8c.hex_30.Thm_quintupleActualJumpRectangleCountV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set Filter Kyprianou.Ch04 Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
local instance quintupleSpecDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem quintupleJumpLawOfOriginalPredictableIndicatorCompensatorV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X L : NNReal → Ω → ℝ) (ν : Measure ℝ)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      Measurable (fun t => X t w) ∧ Measurable (fun t => L t w) ∧
      (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w))) ∧
      ∀ t : NNReal, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w})
    (hG : IsStronglyPredictable F (fun t w => sSup {r : NNReal |
        r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}))
    (hH : IsStronglyPredictable F (fun t w => sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}))
    (hL : IsStronglyPredictable F L)
    (hComp : ∀ E : Set ((NNReal × Ω) × ℝ), MeasurableSet[F.predictable.prod inferInstance] E →
      let S (w : Ω) : Set (ℝ × ℝ) := {z | ((z.1.toNNReal,w),z.2) ∈ E}
      AEMeasurable (fun w => pathJumpMeasure X L w (S w)) P ∧
      (∫⁻ w, pathJumpMeasure X L w (S w) ∂P) =
        ∫⁻ w, ∫⁻ u : ℝ in Ioi 0, ν {z : ℝ | ((u.toNNReal,w),z) ∈ E} ∂volume ∂P)
    (x : ℝ) (hx : 0 < x) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAt : MeasurableSet At) (hAs : MeasurableSet As) (hAu : MeasurableSet Au)
    (hAv : MeasurableSet Av) (hAy : MeasurableSet Ay) (hPos : Au ⊆ Ioi (0 : ℝ)) :
    P {w | let lifetime : Ω → WithTop NNReal := fun _ => ⊤
      let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x w
      let g := lastMaximumContactBeforeUpcrossing X x w
      let high := maximumBeforeUpcrossing X x w
      Kyprianou.Ch05.PassageFinite X lifetime x w ∧
      (tau - g) ∈ At ∧ g ∈ As ∧ (X tau w - x) ∈ Au ∧ (x - L tau w) ∈ Av ∧
        (x - high) ∈ Ay} =
    ∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
      let t := u.toNNReal
      let g := sSup {r : NNReal | r < t ∧ X r w = Kyprianou.Ch06.runningMaximum X r w}
      let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
      let d := high - L t w
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ (x - high + d) ∈ Av
      then ν {z : ℝ | 0 < z - (x - high + d) ∧ z - (x - high + d) ∈ Au}
      else 0 ∂volume ∂P := by sorry
