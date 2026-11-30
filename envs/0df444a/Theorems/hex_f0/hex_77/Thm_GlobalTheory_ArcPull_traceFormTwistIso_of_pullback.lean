-- Prove2me | Theorems.hex_f0.hex_77.Thm_GlobalTheory_ArcPull_traceFormTwistIso_of_pullback
-- name    : GlobalTheory.ArcPull.traceFormTwistIso_of_pullback
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:52.630887+00:00
-- url     : https://prove2.me/theorems/f077924d-f5e9-5052-9de3-4edae247722b
-- title:
--   Arc Pull: trace Form Twist Iso of pullback
-- statement:
--   The Arc Pull construction uses the trace Form Twist Iso of pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TraceFormTwistIsoOfPullback.lean#L214-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TraceFormTwistIsoOfPullback.lean#L214-L274

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
variable {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X]

theorem GlobalTheory.ArcPull.traceFormTwistIso_of_pullback (hφ : Function.Injective φ) {oa : D.OAct O} {oa' : D'.OAct O}
    (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y)
    (ho : ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left) {w0 : O} (h : TraceFormTwistIso D oa w0) :
    TraceFormTwistIso D' oa' w0 := by sorry
