-- Prove2me | Theorems.hex_ea.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_awayMap
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_awayMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:39.575274+00:00
-- url     : https://prove2.me/theorems/ea422df1-0393-4458-99ef-ef5d80837d73
-- title:
--   Cl Sch: chart Val away Map
-- statement:
--   The Cl Sch construction uses the chart Val away Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L201-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L201-L219

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_awayMap {f g y : rees o x} {d e : ℕ} (hf : f ∈ grading o x d)
    (hg : g ∈ grading o x e) (hy : y = f * g) (hu : IsUnit (ev f)) (hv : IsUnit (ev y))
    (z : Away (grading o x) f) :
    chartVal y hv (awayMap (grading o x) hg hy z) = chartVal f hu z := by sorry
