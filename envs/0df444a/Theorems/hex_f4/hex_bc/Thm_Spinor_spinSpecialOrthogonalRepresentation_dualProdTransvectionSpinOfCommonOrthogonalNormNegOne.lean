-- Prove2me | Theorems.hex_f4.hex_bc.Thm_Spinor_spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
-- name    : Spinor.spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:22.125604+00:00
-- url     : https://prove2.me/theorems/f4bc5ab2-b792-5d45-a1e6-88a9d913ea7e
-- title:
--   Spinor: spin Special Orthogonal Representation dual Prod Transvection Spin Of Common Orthogonal Norm Neg One
-- statement:
--   The spin element attached to the explicit hyperbolic transvection maps to the corresponding
--   split-special-orthogonal transvection.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5125-L5158
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5125-L5158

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

theorem Spinor.spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
    {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W]
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (c : Module.Dual K W × W)
    (hc : QuadraticForm.dualProd K W c = -1)
    (hac : QuadraticMap.polar (QuadraticForm.dualProd K W) (δ, 0) c = 0)
    (hbc : QuadraticMap.polar (QuadraticForm.dualProd K W) (0, w) c = 0) :
    spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)
        (dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
          (K := K) (W := W) δ w hδ c hc hac hbc) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (LinearEquiv.transvection (f := -δ) (v := w) (by simpa using hδ)) := by sorry
