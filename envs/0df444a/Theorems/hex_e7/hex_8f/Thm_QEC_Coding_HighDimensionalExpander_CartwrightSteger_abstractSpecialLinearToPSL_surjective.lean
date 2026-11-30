-- Prove2me | Theorems.hex_e7.hex_8f.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_abstractSpecialLinearToPSL_surjective
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.abstractSpecialLinearToPSL_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:43:33.263018+00:00
-- url     : https://prove2.me/theorems/e78f192e-03ba-4bba-9a65-bed40d38f1ee
-- title:
--   Cartwright Steger: abstract Special Linear To PSL surjective
-- statement:
--   The Cartwright Steger construction uses the abstract Special Linear To PSL surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Projective/SpecialLinear.lean#L529-L535
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Projective/SpecialLinear.lean#L529-L535

import Definitions.hex_01.hex_38.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Congruence_Congruence
import Mathlib.GroupTheory.GroupAction.Iwasawa
import Mathlib.GroupTheory.IsPerfect
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Independence
import Definitions.hex_74.hex_55.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Projective_SpecialLinear
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Matrix
open scoped commutatorElement
open scoped Pointwise
open scoped LinearAlgebra.Projectivization
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.abstractSpecialLinearToPSL_surjective
    (P : BasePrime) (r : Rank) (level : Nat) :
    Function.Surjective (abstractSpecialLinearToPSL P r level) := by sorry
