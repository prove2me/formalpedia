-- Prove2me | Theorems.hex_dd.hex_02.Thm_GlobalTheory_BCT_TraceBlocks_finPtHom_apply
-- name    : GlobalTheory.BCT.TraceBlocks.finPtHom_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T22:48:43.047641+00:00
-- url     : https://prove2.me/theorems/dd021bd1-6e7f-5552-9923-0b5339a35545
-- title:
--   Trace Blocks: fin Pt Hom apply
-- statement:
--   The Trace Blocks construction uses the fin Pt Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinPtHomApply.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinPtHomApply.lean#L61-L61

import Mathlib
import Definitions.hex_c6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWsp
import Definitions.hex_3a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentDefiniteUnitaryFinitePartEqLocalPo
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.TraceBlocks.finPtHom_apply (γ : UE E n) : finPtHom γ = finPt γ := by sorry
