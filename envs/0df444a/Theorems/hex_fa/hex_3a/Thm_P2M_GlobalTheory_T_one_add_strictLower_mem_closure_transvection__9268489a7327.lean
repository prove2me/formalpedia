-- Prove2me | Theorems.hex_fa.hex_3a.Thm_P2M_GlobalTheory_T_one_add_strictLower_mem_closure_transvection__9268489a7327
-- name    : P2M_GlobalTheory_T_one_add_strictLower_mem_closure_transvection__9268489a7327
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:55:14.657207+00:00
-- url     : https://prove2.me/theorems/fa3ab1d8-b99b-56a4-94fa-08971e90cf40
-- title:
--   P2 M Global Theory T one add strict Lower mem closure transvection  9268489a7327: P2 M Global Theory T one add strict Lower mem closure transvection  9268489a7327
-- statement:
--   The P2 M Global Theory T one add strict Lower mem closure transvection  9268489a7327 construction uses the P2 M Global Theory T one add strict Lower mem closure transvection  9268489a7327 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneAddStrictLowerMemClosureTransvectionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneAddStrictLowerMemClosureTransvectionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictLowerMemClosureTransvection
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_3a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictLowerMemClosureTransvectionStatement
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_one_add_strictLower_mem_closure_transvection__9268489a7327 : ∀ (R : Type) [CommRing R] (N : ℕ) (c : Matrix (Fin N) (Fin N) R), (∀ a b, a ≤ b → c a b = 0) → 1 + c ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by sorry

alias «GlobalTheory».«T».«one_add_strictLower_mem_closure_transvection'» := P2M_GlobalTheory_T_one_add_strictLower_mem_closure_transvection__9268489a7327
