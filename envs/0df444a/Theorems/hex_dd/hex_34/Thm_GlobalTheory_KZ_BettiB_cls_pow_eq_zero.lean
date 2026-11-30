-- Prove2me | Theorems.hex_dd.hex_34.Thm_GlobalTheory_KZ_BettiB_cls_pow_eq_zero
-- name    : GlobalTheory.KZ.BettiB.cls_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:03.561101+00:00
-- url     : https://prove2.me/theorems/dd3413c1-efa5-4caf-969b-c7b40d7985b6
-- title:
--   Betti B: cls pow eq zero
-- statement:
--   The Betti B construction uses the cls pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfBettiKummerRelationPadicZero.lean#L26-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqZeroOfBettiKummerRelationPadicZero.lean#L26-L34

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_51.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerRootMem
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfBettiKummerRelationPadicZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB

theorem GlobalTheory.KZ.BettiB.cls_pow_eq_zero {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime]
    (n : ℕ) (g : X.Kˣ) : X.cls l n (g ^ (l ^ n)) = 0 := by sorry
