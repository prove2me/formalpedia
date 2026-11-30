-- Prove2me | Theorems.hex_ff.hex_36.Thm_GlobalTheory_FinGL_GGFree_sg_apply
-- name    : GlobalTheory.FinGL.GGFree.sg_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:37:29.311096+00:00
-- url     : https://prove2.me/theorems/ff36a946-1478-4b22-8fe2-5ab6b792c676
-- title:
--   GGFree: sg apply
-- statement:
--   The GGFree construction uses the sg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L272-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L272-L273

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.GGFree.sg_apply (g : GL (Fin r) F) (a b : Fin r) :
    (sg g : Matrix (Fin r) (Fin r) F) a b = (g : Matrix (Fin r) (Fin r) F) b.rev a.rev := by sorry
