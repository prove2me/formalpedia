-- Prove2me | Theorems.hex_fe.hex_c8.Thm_Spinor_splitCliffordAction_eq_smul_exteriorMap_of_unit_conj_primal_eq
-- name    : Spinor.splitCliffordAction_eq_smul_exteriorMap_of_unit_conj_primal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:22:49.727507+00:00
-- url     : https://prove2.me/theorems/fec8d263-2968-5661-b55b-d592a7eac875
-- title:
--   Spinor: split Clifford Action eq smul exterior Map of unit conj primal eq
-- statement:
--   On the split exterior model `⋀W`, any invertible Clifford element whose conjugation sends each
--   primal generator `(0,w)` to the Levi image of `g w` acts by a scalar multiple of the natural
--   exterior action of `g`, with the scalar determined by the vacuum vector.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L804-L871
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L804-L871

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

theorem Spinor.splitCliffordAction_eq_smul_exteriorMap_of_unit_conj_primal_eq
    {W : Submodule K V} [FiniteDimensional K W]
    (x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) (g : W ≃ₗ[K] W) (c : K)
    (hprimal : ∀ w : W,
        ConjAct.toConjAct x •
            CliffordAlgebra.ι (QuadraticForm.dualProd K W) ((0 : Module.Dual K W), w) =
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (0, g w))
    (h1 : splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        algebraMap K (IsotropicExteriorModel (K := K) W) c) :
    splitCliffordAction (K := K) W (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
      c • (ExteriorAlgebra.map (g : W →ₗ[K] W)).toLinearMap := by sorry
