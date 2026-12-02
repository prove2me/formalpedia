-- Prove2me | Theorems.hex_fb.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_AdaptedLen_emb_bij
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.emb_bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T17:30:36.612146+00:00
-- url     : https://prove2.me/theorems/fb4d1d27-8476-58c7-9fe9-3202cdcbff8e
-- title:
--   Adapted Len: emb bij
-- statement:
--   The Adapted Len construction uses the emb bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormSqEqAdaptedFrameSum.lean#L63-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormSqEqAdaptedFrameSum.lean#L63-L97

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_76.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormSqEqAdaptedFrameSum
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.emb_bij {Ψ : Type} {σ : Ψ → (𝓞 E →+* ℂ)} (h : IsCMFam σ) :
    Function.Bijective (fun p : Ψ × Bool =>
      if p.2 then (starRingEnd ℂ).comp (embOf (σ p.1)) else embOf (σ p.1)) := by sorry
