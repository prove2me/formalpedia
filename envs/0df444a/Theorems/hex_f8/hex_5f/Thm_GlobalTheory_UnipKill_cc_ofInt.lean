-- Prove2me | Theorems.hex_f8.hex_5f.Thm_GlobalTheory_UnipKill_cc_ofInt
-- name    : GlobalTheory.UnipKill.cc_ofInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:44:34.22156+00:00
-- url     : https://prove2.me/theorems/f85f6b63-99c6-5ded-8577-71774fc4bfc2
-- title:
--   Unip Kill: cc of Int
-- statement:
--   The Unip Kill construction uses the cc of Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean#L26-L26

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.UnipKill.cc_ofInt (x : 𝓞 E) : cc (x : E) = IsCMField.ringOfIntegersComplexConj E x := by sorry
