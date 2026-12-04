-- Prove2me | Theorems.hex_f6.hex_94.Thm_GlobalTheory_PadicComplQuot_quot_completion
-- name    : GlobalTheory.PadicComplQuot.quot_completion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:10.660292+00:00
-- url     : https://prove2.me/theorems/f694ff1d-b19f-5d4d-9852-a06465b9817c
-- title:
--   Padic Compl Quot: quot completion
-- statement:
--   The Padic Compl Quot construction uses the quot completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionQuotientKerEq.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionQuotientKerEq.lean#L13-L32

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
open GlobalTheory GlobalTheory.PadicComplQuot

theorem GlobalTheory.PadicComplQuot.quot_completion (p : ℕ) (A : Type) [CommRing A] (_hp : IsSMulRegular A (p : A)) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})).comp
        (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A))) ∧
      RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})).comp
        (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A))) = Ideal.span {(p : A)} := by sorry
