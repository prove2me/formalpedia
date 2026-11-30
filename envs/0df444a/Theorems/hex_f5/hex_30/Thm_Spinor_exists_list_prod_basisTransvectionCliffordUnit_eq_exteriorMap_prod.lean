-- Prove2me | Theorems.hex_f5.hex_30.Thm_Spinor_exists_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
-- name    : Spinor.exists_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:07.585317+00:00
-- url     : https://prove2.me/theorems/f53056bf-82ad-5efb-9f2a-aa9d385073a1
-- title:
--   Spinor: exists list prod basis Transvection Clifford Unit eq exterior Map prod
-- statement:
--   A list of basis-transvection Clifford units gives an explicit even unitary lift whose split
--   action is exactly the exterior action of the corresponding transvection product.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1987-L2027
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1987-L2027

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
omit [FiniteDimensional K V]

theorem Spinor.exists_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (L : List (Matrix.TransvectionStruct ι K)) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (ExteriorAlgebra.map
          ((((L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod :
              W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by sorry
