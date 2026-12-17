-- Prove2me | Theorems.hex_eb.hex_9c.Thm_GlobalTheory_T_graded_gram_dual_reverse
-- name    : GlobalTheory.T.graded_gram_dual_reverse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:24.013339+00:00
-- url     : https://prove2.me/theorems/eb9c1b76-5fe3-5d1e-a6be-0aba46ab8770
-- title:
--   T: graded gram dual reverse
-- statement:
--   The T construction uses the graded gram dual reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramDualReverseStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramDualReverseStatement.lean#L8-L9

import Mathlib
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverse
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_8f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverseStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame GlobalTheory.GradedNorm GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.graded_gram_dual_reverse : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ), M.PosDef → ∀ k : Fin q, (GlobalTheory.HermFrame.gradedGram (GlobalTheory.CurvInterp.dualRev Mᵀ) k () ()).re = (GlobalTheory.GradedNorm.grSq M (Fin.rev k))⁻¹ := by sorry
