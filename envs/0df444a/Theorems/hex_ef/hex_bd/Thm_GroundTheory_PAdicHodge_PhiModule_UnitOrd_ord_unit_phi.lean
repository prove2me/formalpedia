-- Prove2me | Theorems.hex_ef.hex_bd.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_phi
-- name    : GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_phi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:29.154668+00:00
-- url     : https://prove2.me/theorems/efbdd663-be7e-4493-ad57-f5c3d2d9b71a
-- title:
--   Unit Ord: ord unit phi
-- statement:
--   The Unit Ord construction uses the ord unit phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L147-L149

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable (v : UnitOrd R φ)

theorem GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_phi {x : R} (hx : IsUnit x) :
    v.ord (hx.map φ).unit = v.ord hx.unit := by sorry
