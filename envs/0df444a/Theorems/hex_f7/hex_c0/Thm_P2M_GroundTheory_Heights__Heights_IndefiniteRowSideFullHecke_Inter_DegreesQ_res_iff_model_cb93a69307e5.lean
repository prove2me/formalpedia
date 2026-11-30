-- Prove2me | Theorems.hex_f7.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_res_iff_model_cb93a69307e5
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_res_iff_model_cb93a69307e5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:55:48.980822+00:00
-- url     : https://prove2.me/theorems/f7c08581-3ecf-433b-856b-fab19229f645
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q res iff model cb93a69307e5: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q res if
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q res iff model cb93a69307e5 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Degrees Q res iff model cb93a69307e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean#L51-L59

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_res_iff_model_cb93a69307e5 (hI : IntBridge.Statement) :
    DegreeGenericRes.Statement ↔ DegreesQModel.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«DegreesQ».«res_iff_model» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_DegreesQ_res_iff_model_cb93a69307e5
