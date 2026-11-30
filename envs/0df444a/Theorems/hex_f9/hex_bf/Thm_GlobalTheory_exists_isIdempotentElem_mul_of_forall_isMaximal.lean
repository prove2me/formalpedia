-- Prove2me | Theorems.hex_f9.hex_bf.Thm_GlobalTheory_exists_isIdempotentElem_mul_of_forall_isMaximal
-- name    : GlobalTheory.exists_isIdempotentElem_mul_of_forall_isMaximal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:06:43.403091+00:00
-- url     : https://prove2.me/theorems/f9bfa19a-f3f5-40ee-ad02-556aeb218176
-- title:
--   Global Theory: exists is Idempotent Elem mul of forall is Maximal
-- statement:
--   The Global Theory construction uses the exists is Idempotent Elem mul of forall is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicEqOneOfForallPrimeMaximal.lean#L50-L66

import Mathlib
import Definitions.hex_22.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicEqOneOfForallPrimeMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PrimeSpectrum
open GlobalTheory
variable {R : Type} [CommRing R]

theorem GlobalTheory.exists_isIdempotentElem_mul_of_forall_isMaximal
    (hR : ∀ P : Ideal R, P.IsPrime → P.IsMaximal) (a : R) :
    ∃ e b : R, IsIdempotentElem e ∧ a * b = e ∧ ∀ p : Ideal R, p.IsPrime → a ∉ p → e ∉ p := by sorry
