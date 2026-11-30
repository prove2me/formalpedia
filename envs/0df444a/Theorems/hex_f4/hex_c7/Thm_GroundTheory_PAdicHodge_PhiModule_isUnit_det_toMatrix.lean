-- Prove2me | Theorems.hex_f4.hex_c7.Thm_GroundTheory_PAdicHodge_PhiModule_isUnit_det_toMatrix
-- name    : GroundTheory.PAdicHodge.PhiModule.isUnit_det_toMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:20:05.401198+00:00
-- url     : https://prove2.me/theorems/f4c7b6d8-104c-48ca-954a-c797f762313d
-- title:
--   Phi Module: is Unit det to Matrix
-- statement:
--   The Phi Module construction uses the is Unit det to Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L97-L99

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

theorem GroundTheory.PAdicHodge.PhiModule.isUnit_det_toMatrix (b b' : Basis ι R M) : IsUnit (b.toMatrix b').det := by sorry
