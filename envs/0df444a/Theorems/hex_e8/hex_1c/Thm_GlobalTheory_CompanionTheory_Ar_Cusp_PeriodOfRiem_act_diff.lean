-- Prove2me | Theorems.hex_e8.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodOfRiem_act_diff
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.act_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:28:25.256289+00:00
-- url     : https://prove2.me/theorems/e81c1f1a-e029-580e-a8d2-e903bae0e911
-- title:
--   Period Of Riem: act diff
-- statement:
--   The Period Of Riem construction uses the act diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L239-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicPeriodFamily.lean#L239-L261

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicPeriodFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g n : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PeriodOfRiem.act_diff (R : (Fin n → ℂ) → RiemLat E g Λ) (U : Set (Fin n → ℂ)) (x : Fin g → Λ)
    (hP : ∀ y, DifferentiableOn ℂ (fun t => (R t).P y) U)
    (hdet : ∀ t ∈ U, (Matrix.of fun a j => (R t).P (x j) a).det ≠ 0) (c : 𝓞 E) (u : Fin g → ℂ) :
    DifferentiableOn ℂ (fun t => (R t).B c u) U := by sorry
