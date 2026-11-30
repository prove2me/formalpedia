-- Prove2me | Theorems.hex_dd.hex_bf.Thm_GlobalTheory_CardLength_lenAt_congr
-- name    : GlobalTheory.CardLength.lenAt_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T11:05:49.068996+00:00
-- url     : https://prove2.me/theorems/ddbf70ee-c594-4235-8c1d-f4403e0282a5
-- title:
--   Card Length: len At congr
-- statement:
--   The Card Length construction uses the len At congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCardEqFinsumLengthLocalizedMaximal.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCardEqFinsumLengthLocalizedMaximal.lean#L18-L24

import Mathlib
import Definitions.hex_1c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardEqFinsumLengthLocalizedMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CardLength
variable {R : Type} [CommRing R]

theorem GlobalTheory.CardLength.lenAt_congr (w : Ideal R) [w.IsPrime] {M N : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] N) : lenAt w M = lenAt w N := by sorry
