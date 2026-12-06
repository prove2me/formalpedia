-- Prove2me | Theorems.hex_ec.hex_70.Thm_GlobalTheory_IndJacBlock_b2_injective
-- name    : GlobalTheory.IndJacBlock.b2_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:43.169645+00:00
-- url     : https://prove2.me/theorems/ec70eadf-3726-510f-973f-2bf0aec2128f
-- title:
--   Ind Jac Block: b2 injective
-- statement:
--   The Ind Jac Block construction uses the b2 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlockCharactersDistinct.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviBlockCharactersDistinct.lean#L25-L32

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCharactersDistinct
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.b2_injective {n d : ℕ} (h : 2 * n ≠ d) {i j : Fin 2} (hij : i ≠ j) :
    (b2 n d i : ℝ) ≠ (b2 n d j : ℝ) := by sorry
