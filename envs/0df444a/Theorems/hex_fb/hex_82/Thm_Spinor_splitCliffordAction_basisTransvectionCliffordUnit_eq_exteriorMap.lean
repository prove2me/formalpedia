-- Prove2me | Theorems.hex_fb.hex_82.Thm_Spinor_splitCliffordAction_basisTransvectionCliffordUnit_eq_exteriorMap
-- name    : Spinor.splitCliffordAction_basisTransvectionCliffordUnit_eq_exteriorMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:57.944751+00:00
-- url     : https://prove2.me/theorems/fb82bf47-963e-5827-acf0-0f53c4923619
-- title:
--   Spinor: split Clifford Action basis Transvection Clifford Unit eq exterior Map
-- statement:
--   The basis-transvection Clifford unit acts exactly as the matching basis transvection on the split
--   exterior model.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1766-L1785
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L1766-L1785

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

theorem Spinor.splitCliffordAction_basisTransvectionCliffordUnit_eq_exteriorMap
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    splitCliffordAction (K := K) W
        ((basisTransvectionCliffordUnit (K := K) (W := W) b t :
            (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
          CliffordAlgebra (QuadraticForm.dualProd K W)) =
      (ExteriorAlgebra.map
        ((basisTransvectionLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) : W →ₗ[K] W)).toLinearMap := by sorry
