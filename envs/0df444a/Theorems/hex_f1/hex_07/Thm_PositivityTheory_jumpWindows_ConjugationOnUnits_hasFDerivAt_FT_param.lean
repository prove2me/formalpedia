-- Prove2me | Theorems.hex_f1.hex_07.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_hasFDerivAt_FT_param
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.hasFDerivAt_FT_param
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:27:34.876305+00:00
-- url     : https://prove2.me/theorems/f10771a9-dfd1-5123-b26f-136cc7d76d67
-- title:
--   Conjugation On Units: has FDeriv At FT param
-- statement:
--   The Conjugation On Units construction uses the has FDeriv At FT param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L234-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L234-L281

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {V P X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] (β : V →L[ℝ] V →L[ℝ] ℝ)

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.hasFDerivAt_FT_param (y : V) {Ψ : P × V → X} {s : Set P} {k : Set V} (hs : IsOpen s)
    (hk : IsCompact k) (hΨ : ContDiffOn ℝ 1 Ψ (s ×ˢ Set.univ)) (h0 : ∀ p ∈ s, ∀ x ∉ k, Ψ (p, x) = 0)
    {p0 : P} (hp0 : p0 ∈ s) (L : V → P →L[ℝ] X) (hL : ∀ x, HasFDerivAt (fun p => Ψ (p, x)) (L x) p0) :
    ∃ D' : P →L[ℝ] X, (∀ Z, D' Z = ∫ x, Complex.exp (-(β x y : ℝ) * Complex.I) • L x Z ∂μ) ∧
      HasFDerivAt (fun p => FT μ β (fun x => Ψ (p, x)) y) D' p0 := by sorry
