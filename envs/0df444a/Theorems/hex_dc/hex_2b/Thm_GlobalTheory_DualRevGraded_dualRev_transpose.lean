-- Prove2me | Theorems.hex_dc.hex_2b.Thm_GlobalTheory_DualRevGraded_dualRev_transpose
-- name    : GlobalTheory.DualRevGraded.dualRev_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:23.77394+00:00
-- url     : https://prove2.me/theorems/dc2b3928-35f1-5642-b30a-80110a7a1054
-- title:
--   Dual Rev Graded: dual Rev transpose
-- statement:
--   The Dual Rev Graded construction uses the dual Rev transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramDualReverse.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramDualReverse.lean#L17-L19

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSq
import Definitions.hex_46.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRev
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverse
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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
open GlobalTheory GlobalTheory.DualRevGraded

theorem GlobalTheory.DualRevGraded.dualRev_transpose {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ) :
    dualRev Mᵀ = (M⁻¹).submatrix Fin.rev Fin.rev := by sorry
