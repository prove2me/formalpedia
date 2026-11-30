-- Prove2me | Theorems.hex_f7.hex_54.Thm_GlobalTheory_SepAverage_comm_poly
-- name    : GlobalTheory.SepAverage.comm_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:12.209911+00:00
-- url     : https://prove2.me/theorems/f754f2f8-ccba-5c95-b1a7-eea99b676328
-- title:
--   Sep Average: comm poly
-- statement:
--   The Sep Average construction uses the comm poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentSeparabilityAverage.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentSeparabilityAverage.lean#L46-L51

import Mathlib
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSeparabilityAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepAverage

theorem GlobalTheory.SepAverage.comm_poly {C : Type} [CommRing C] {H : Type*} [AddCommGroup H] [Module C H]
    (a p : Module.End C H) (h : a * p = p * a) :
    a * (p * p * 3 - p * p * p * 2) = (p * p * 3 - p * p * p * 2) * a := by sorry
