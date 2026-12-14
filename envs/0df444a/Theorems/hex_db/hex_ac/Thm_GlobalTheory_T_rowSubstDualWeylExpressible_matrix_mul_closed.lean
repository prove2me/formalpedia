-- Prove2me | Theorems.hex_db.hex_ac.Thm_GlobalTheory_T_rowSubstDualWeylExpressible_matrix_mul_closed
-- name    : GlobalTheory.T.rowSubstDualWeylExpressible_matrix_mul_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:57:22.447894+00:00
-- url     : https://prove2.me/theorems/dbac5602-b98b-57d7-8aa3-4e2d2fb79ea3
-- title:
--   T: row Subst Dual Weyl Expressible matrix mul closed
-- statement:
--   The T construction uses the row Subst Dual Weyl Expressible matrix mul closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowSubstDualWeylExpressibleMatrixMulClosedStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowSubstDualWeylExpressibleMatrixMulClosedStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d5.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosed
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_f0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosedStatement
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

theorem GlobalTheory.T.rowSubstDualWeylExpressible_matrix_mul_closed : ∀ (O : Type) [CommRing O] (N : ℕ) (ν : Fin N → ℕ) (R : Type) [CommRing R] [Algebra O R] (Y Y' : Matrix (Fin N) (Fin N) R), Expr O N ν R Y → Expr O N ν R Y' → Expr O N ν R (Y * Y') := by sorry
