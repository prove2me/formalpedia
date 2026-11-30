-- Prove2me | Theorems.hex_dd.hex_6b.Thm_Spinor_dualProdLineScalingHom_injective
-- name    : Spinor.dualProdLineScalingHom_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:40.293134+00:00
-- url     : https://prove2.me/theorems/dd6be0ae-1908-52b1-b276-ade1c61c05a3
-- title:
--   Spinor: dual Prod Line Scaling Hom injective
-- statement:
--   The split-line scaling family is faithful: the scalar is recovered from the action on the
--   primal basis vector.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3953-L3983
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3953-L3983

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
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K] [Invertible (2 : K)]

theorem Spinor.dualProdLineScalingHom_injective :
    Function.Injective (dualProdLineScalingHom (K := K)) := by sorry
