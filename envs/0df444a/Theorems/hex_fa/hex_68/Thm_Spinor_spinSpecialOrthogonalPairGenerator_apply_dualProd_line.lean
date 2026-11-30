-- Prove2me | Theorems.hex_fa.hex_68.Thm_Spinor_spinSpecialOrthogonalPairGenerator_apply_dualProd_line
-- name    : Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_line
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:38.146439+00:00
-- url     : https://prove2.me/theorems/fa681461-7872-5f4c-b45b-2361b640c812
-- title:
--   Spinor: spin Special Orthogonal Pair Generator apply dual Prod line
-- statement:
--   Every split line pair generator acts by a square scalar on the primal line and the inverse
--   square on the dual line.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3767-L3800
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3767-L3800

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_line
    (a b : Kˣ) (d : Module.Dual K K) (u : K) :
    (spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K K)
        (-(((a : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (a : K))
        (-(((b : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (b : K))
        (by simp [QuadraticForm.dualProd])
        (by simp [QuadraticForm.dualProd])).1 (d, u) =
      ((((b : K) / a) ^ 2 : K) • d, (((a : K) / b) ^ 2 : K) * u) := by sorry
