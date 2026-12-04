-- Prove2me | Theorems.hex_ff.hex_cc.Thm_GlobalTheory_KFinSmoothModel_exists_avg
-- name    : GlobalTheory.KFinSmoothModel.exists_avg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:20.198559+00:00
-- url     : https://prove2.me/theorems/ffcca542-0153-5e1f-a2c0-3298ec59f439
-- title:
--   KFin Smooth Model: exists avg
-- statement:
--   The KFin Smooth Model construction uses the exists avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/KFiniteVectorsSmoothHypDet.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/KFiniteVectorsSmoothHypDet.lean#L21-L45

import Mathlib
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmooth
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_1c.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmoothHypDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.KFinSmoothModel
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GlobalTheory.KFinSmoothModel.exists_avg (ρ : G → H →L[ℂ] H) (hρ : ∀ u, Continuous fun x => ρ x u)
    {w : G → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    ∃ T : H →L[ℂ] H, ∀ u, T u = ∫ x, w x • ρ x u ∂μ := by sorry
