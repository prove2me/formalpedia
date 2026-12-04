-- Prove2me | Theorems.hex_e0.hex_b6.Thm_GlobalTheory_CharPair_leftInv_mR
-- name    : GlobalTheory.CharPair.leftInv_mR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:13:48.354743+00:00
-- url     : https://prove2.me/theorems/e0b62f9a-b9f6-5310-a48f-d745b7132cc8
-- title:
--   Char Pair: left Inv m R
-- statement:
--   The Char Pair construction uses the left Inv m R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveRankEmbedding.lean#L15-L22

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_30.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair

theorem GlobalTheory.CharPair.leftInv_mR (P Q R : ℕ) (h : P ≤ R) (a : Fin P) (b : Fin Q) :
    aeval (leftInvVal P Q R) (mR P Q R a b) = (X (a, b) : Mdl P Q) := by sorry
