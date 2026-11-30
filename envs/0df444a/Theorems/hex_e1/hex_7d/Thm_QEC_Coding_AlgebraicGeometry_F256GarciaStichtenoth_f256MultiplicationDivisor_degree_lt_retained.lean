-- Prove2me | Theorems.hex_e1.hex_7d.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256MultiplicationDivisor_degree_lt_retained
-- name    : QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256MultiplicationDivisor_degree_lt_retained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:27:48.835197+00:00
-- url     : https://prove2.me/theorems/e17d96c9-4a63-411c-a351-569818fe03c9
-- title:
--   F256 Garcia Stichtenoth: f256 Multiplication Divisor degree lt retained
-- statement:
--   The F256 Garcia Stichtenoth construction uses the f256 Multiplication Divisor degree lt retained property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Codes/NormalClosureShortening.lean#L205-L212
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Codes/NormalClosureShortening.lean#L205-L212

import Definitions.hex_d0.hex_73.Def_QEC_Coding_AlgebraicGeometry_Codes_NormalClosureEvaluation
import Definitions.hex_62.hex_54.Def_QEC_Coding_AlgebraicGeometry_Codes_EvaluationShortening
import Definitions.hex_c7.hex_a4.Def_QEC_Coding_AlgebraicGeometry_Codes_NormalClosureShortening
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule

theorem QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256MultiplicationDivisor_degree_lt_retained (i : ℕ) :
    Divisor.degree GlobalPlace.residueDegree (f256MultiplicationDivisor i) <
      Fintype.card (F256MultiplicationRetained i) := by sorry
