-- Prove2me | Theorems.hex_e9.hex_87.Thm_GlobalTheory_BCAllPlaces_allRep_isoLoc
-- name    : GlobalTheory.BCAllPlaces.allRep_isoLoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:59:56.931057+00:00
-- url     : https://prove2.me/theorems/e9872616-615e-55b5-9414-49ca89cf664c
-- title:
--   BCAll Places: all Rep iso Loc
-- statement:
--   The BCAll Places construction uses the all Rep iso Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChangeTwist.lean#L81-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChangeTwist.lean#L81-L110

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.BCAllPlaces
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.TwistLG GlobalTheory.BCGal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)

theorem GlobalTheory.BCAllPlaces.allRep_isoLoc (hGal : TieGal N A) (c : ℝ) (Pa : List (Part A.CG)) (hne : Pa ≠ [])
    (hd : ∀ p ∈ Pa, 1 ≤ p.d)
    (h : ∀ p ∈ Pa, ∀ k < p.d, AllRep N A i p.a fun w =>
      A.lpTw (A.locG p.π w) (((p.d : ℝ) - 1) / 2 - k + c)) :
    AllRep N A i (rankIso N A Pa) fun w => A.lpTw (isoLoc N A Pa w) c := by sorry
