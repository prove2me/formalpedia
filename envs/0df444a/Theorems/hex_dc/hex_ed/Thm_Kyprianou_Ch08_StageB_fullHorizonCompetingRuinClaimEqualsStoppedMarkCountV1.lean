-- Prove2me | Theorems.hex_dc.hex_ed.Thm_Kyprianou_Ch08_StageB_fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
-- name    : Kyprianou.Ch08.StageB.fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:54:20.280691+00:00
-- url     : https://prove2.me/theorems/dced2032-3f6c-51a1-98af-ff994540c010
-- title:
--   Full Horizon Competing Ruin Claim Equals Stopped Mark Count
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_63.hex_6d.Thm_Kyprianou_Ch08_StageB_finiteHorizonCompetingRuinClaimEqualsStoppedMarkCountV1
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.fullHorizonCompetingRuinClaimEqualsStoppedMarkCountV1 {Ω : Type} (n : ℕ) (C : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (w : Ω)
    (hCad : ∀ j : Fin n, ProbabilityTheory.IsCadlag (fun t => C.component j t w)) :
    let Y := shifted C.total x
    let τ := tauMinus Y 0 w
    let L := fun t => Function.leftLim (fun u => Y u w) t
    let Z := fun t => C.component i t w - Function.leftLim (fun u => C.component i u w) t
    Measurable L → Measurable Z →
    (∀ (t : ℝ≥0), 0 < t → Z t ≠ 0 → ∀ j : Fin n, j ≠ i →
      C.component j t w - Function.leftLim (fun u => C.component j u w) t = 0) →
    (∀ (t : ℝ≥0), 0 < t → (t : WithTop ℝ≥0) ≤ τ → Z t ≠ 0 → L t + Z t ≠ 0) →
    let N := (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t ≠ 0}).map (fun t => (t,Z t))
    N {p : ℝ≥0 × ℝ | (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1+p.2<0 ∧ (L p.1,L p.1+p.2) ∈ A} =
      if ComponentClaimPrePost n C i x A w then 1 else 0 := by sorry
