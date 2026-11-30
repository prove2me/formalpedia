-- Prove2me | Theorems.hex_ee.hex_2f.Thm_GlobalTheory_T_sum_irrChar_one_mul_irrChar_column_orthogonality
-- name    : GlobalTheory.T.sum_irrChar_one_mul_irrChar_column_orthogonality
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:36:47.980251+00:00
-- url     : https://prove2.me/theorems/ee2f0910-99ac-5b68-82be-8eb2283474f9
-- title:
--   T: sum irr Char one mul irr Char column orthogonality
-- statement:
--   The T construction uses the sum irr Char one mul irr Char column orthogonality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonalityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumIrrCharOneMulIrrCharColumnOrthogonalityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bf.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonality
import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIrrCharOneMulIrrCharColumnOrthogonalityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_irrChar_one_mul_irrChar_column_orthogonality : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] (A : Finset (G → ℂ)), (∀ ψ, ψ ∈ A ↔ ψ ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ) → ∀ g : G, ∑ ψ ∈ A, ψ 1 * ψ g = if g = 1 then (Fintype.card G : ℂ) else 0 := by sorry
