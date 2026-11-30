-- Prove2me | Theorems.hex_ef.hex_8b.Thm_GlobalTheory_PrinTwo_Dilation_card_mul_nabs
-- name    : GlobalTheory.PrinTwo.Dilation.card_mul_nabs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:36.119126+00:00
-- url     : https://prove2.me/theorems/ef8bcb56-3dcb-4fb0-854b-f6768261893b
-- title:
--   Dilation: card mul nabs
-- statement:
--   The Dilation construction uses the card mul nabs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L103-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L103-L130

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Dilation.card_mul_nabs {b t : kˣ} {Q : Finset (Set k)}
    (hQ : ∀ B ∈ Q, ∃ c ∈ ball (0 : k) t, B = ball c (b * t)) (hU : ball (0 : k) t = ⋃ B ∈ Q, B) :
    (Q.card : ℝ) * nabs k b = 1 := by sorry
