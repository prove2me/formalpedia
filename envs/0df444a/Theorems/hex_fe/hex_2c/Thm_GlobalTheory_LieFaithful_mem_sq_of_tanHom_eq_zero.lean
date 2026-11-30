-- Prove2me | Theorems.hex_fe.hex_2c.Thm_GlobalTheory_LieFaithful_mem_sq_of_tanHom_eq_zero
-- name    : GlobalTheory.LieFaithful.mem_sq_of_tanHom_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:57:03.937932+00:00
-- url     : https://prove2.me/theorems/fe2c4260-b9fc-5cb3-b4d1-f59a183ded8d
-- title:
--   Lie Faithful: mem sq of tan Hom eq zero
-- statement:
--   The Lie Faithful construction uses the mem sq of tan Hom eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapEqZeroOfCommuteDoubling.lean#L151-L157

import Mathlib
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (ev : R →ₐ[k] k)

theorem GlobalTheory.LieFaithful.mem_sq_of_tanHom_eq_zero (x : R) (h : ∀ lam, tanHom ev lam x = 0) : x ∈ RingHom.ker ev ^ 2 := by sorry
