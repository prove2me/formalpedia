-- Prove2me | Theorems.hex_f0.hex_63.Thm_GlobalTheory_idempotent_mul_aeval_mul
-- name    : GlobalTheory.idempotent_mul_aeval_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:33.1658+00:00
-- url     : https://prove2.me/theorems/f0634698-9b65-4540-8a01-6070a6898fe5
-- title:
--   Global Theory: idempotent mul aeval mul
-- statement:
--   The Global Theory construction uses the idempotent mul aeval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationIntegralClosureArtinianReducedDomain.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationIntegralClosureArtinianReducedDomain.lean#L23-L27

import Mathlib
import Definitions.hex_66.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationIntegralClosureArtinianReducedDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial

theorem GlobalTheory.idempotent_mul_aeval_mul {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {f : A}
    (hf : IsIdempotentElem f) (x : A) (p : R[X]) : f * aeval (f * x) p = f * aeval x p := by sorry
