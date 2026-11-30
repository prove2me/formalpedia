-- Prove2me | Theorems.hex_f7.hex_9a.Thm_GlobalTheory_AbhyankarLocal_toNorm_coe
-- name    : GlobalTheory.AbhyankarLocal.toNorm_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:07:24.921719+00:00
-- url     : https://prove2.me/theorems/f79a1681-c0af-4d59-9221-5547d0b0bd28
-- title:
--   Abhyankar Local: to Norm coe
-- statement:
--   The Abhyankar Local construction uses the to Norm coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocHomAlgebraMap.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocHomAlgebraMap.lean#L17-L19

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarLocal
variable (S L D : Type) [CommRing S] [Field L] [Algebra S L] [CommRing D] [Algebra S D]

theorem GlobalTheory.AbhyankarLocal.toNorm_coe (o : integralClosure S L) :
    ((toNorm S L D o : integralClosure D (TensorProduct S D L)) : TensorProduct S D L) =
      (1 : D) ⊗ₜ[S] (o : L) := by sorry

attribute [defeq] GlobalTheory.AbhyankarLocal.toNorm_coe
