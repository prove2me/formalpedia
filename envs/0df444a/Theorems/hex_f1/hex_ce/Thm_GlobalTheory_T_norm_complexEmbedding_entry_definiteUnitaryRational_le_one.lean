-- Prove2me | Theorems.hex_f1.hex_ce.Thm_GlobalTheory_T_norm_complexEmbedding_entry_definiteUnitaryRational_le_one
-- name    : GlobalTheory.T.norm_complexEmbedding_entry_definiteUnitaryRational_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:46:31.120158+00:00
-- url     : https://prove2.me/theorems/f1cecf44-36e9-5416-8917-c81a14e99ad2
-- title:
--   T: norm complex Embedding entry definite Unitary Rational le one
-- statement:
--   The T construction uses the norm complex Embedding entry definite Unitary Rational le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormComplexEmbeddingEntryDefiniteUnitaryRationalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormComplexEmbeddingEntryDefiniteUnitaryRationalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_85.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormComplexEmbeddingEntryDefiniteUnitaryRational
import Definitions.hex_20.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernSum
import Definitions.hex_27.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormComplexEmbeddingEntryDefiniteUnitaryRationalStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_complexEmbedding_entry_definiteUnitaryRational_le_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (γ : UE E n) (τ : E →+* ℂ) (i j : Fin n), ‖τ (γ.1.val i j)‖ ≤ 1 := by sorry
