-- Prove2me | Theorems.hex_f4.hex_2c.Thm_Spinor_dualProdLineSquareScalingSubgroup_le_pairGeneratorClosure
-- name    : Spinor.dualProdLineSquareScalingSubgroup_le_pairGeneratorClosure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:46.100139+00:00
-- url     : https://prove2.me/theorems/f42cff39-b94d-5d4c-af80-a23947145678
-- title:
--   Spinor: dual Prod Line Square Scaling Subgroup le pair Generator Closure
-- statement:
--   Conversely, every split-line square scaling is already a canonical pair generator, so the
--   generated subgroup is exactly the square-scaling subgroup.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4225-L4239
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L4225-L4239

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

theorem Spinor.dualProdLineSquareScalingSubgroup_le_pairGeneratorClosure :
    dualProdLineSquareScalingSubgroup (K := K) ≤
      Subgroup.closure (spinSpecialOrthogonalPairGeneratorSet (Q := QuadraticForm.dualProd K K)) := by sorry
