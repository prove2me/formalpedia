-- Prove2me | Theorems.hex_e8.hex_8a.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_GlobalAdeleWeilDifferential_smulWeil_eq_zero_iff
-- name    : QEC.Coding.AlgebraicGeometry.GlobalPlace.GlobalAdeleWeilDifferential.smulWeil_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:32:26.244039+00:00
-- url     : https://prove2.me/theorems/e88adf6b-9f02-4e35-bf57-178b9a444e69
-- title:
--   Global Adele Weil Differential: smul Weil eq zero iff
-- statement:
--   The Global Adele Weil Differential construction uses the smul Weil eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Adeles/AdeleWeilDifferential.lean#L372-L386
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/AlgebraicGeometry/Adeles/AdeleWeilDifferential.lean#L372-L386

import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_95.hex_f1.Def_QEC_Coding_AlgebraicGeometry_Adeles_AdeleQuotient
import Definitions.hex_bc.hex_db.Def_QEC_Coding_AlgebraicGeometry_Adeles_AdeleWeilDifferential
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open scoped Polynomial RatFunc WithZero
noncomputable section
variable (k F : Type*) [Field k] [Finite k] [Field F]
variable [π : Algebra (Polynomial k) F] [ρ : Algebra (RatFunc k) F]
variable [τ : IsScalarTower (Polynomial k) (RatFunc k) F]
variable [φ : _root_.FunctionField k F]
variable [s : Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.globalAdeleWeilAlgebra
attribute [local instance] globalAdeleWeilAlgebra
attribute [local instance] QEC.Coding.AlgebraicGeometry.globalAdeleWeilScalarTower
attribute [local instance] globalAdeleWeilScalarTower
open QEC.Coding.AlgebraicGeometry.GlobalPlace
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleWeilRiemannRochFiniteDimensional
attribute [local instance] globalAdeleWeilRiemannRochFiniteDimensional
variable [IsFullConstantField k F]
attribute [local instance] QEC.Coding.AlgebraicGeometry.GlobalPlace.globalAdeleDifferentialSpaceFinite
attribute [local instance] globalAdeleDifferentialSpaceFinite
open QEC.Coding.AlgebraicGeometry.GlobalPlace.GlobalAdeleWeilDifferential
variable {k F}

theorem QEC.Coding.AlgebraicGeometry.GlobalPlace.GlobalAdeleWeilDifferential.smulWeil_eq_zero_iff (x : F) (hx : x ≠ 0)
    (omega : GlobalAdeleWeilDifferential k F) :
    smulWeil x omega = 0 ↔ omega = 0 := by sorry
