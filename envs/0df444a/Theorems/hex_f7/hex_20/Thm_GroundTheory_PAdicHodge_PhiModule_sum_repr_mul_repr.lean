-- Prove2me | Theorems.hex_f7.hex_20.Thm_GroundTheory_PAdicHodge_PhiModule_sum_repr_mul_repr
-- name    : GroundTheory.PAdicHodge.PhiModule.sum_repr_mul_repr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:45.174625+00:00
-- url     : https://prove2.me/theorems/f7204632-3e3f-540e-972a-f96023bf9027
-- title:
--   Phi Module: sum repr mul repr
-- statement:
--   The Phi Module construction uses the sum repr mul repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L72-L78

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

theorem GroundTheory.PAdicHodge.PhiModule.sum_repr_mul_repr (b b' : Basis ι R M) (y : M) (i : ι) :
    ∑ k, b.repr (b' k) i * b'.repr y k = b.repr y i := by sorry
