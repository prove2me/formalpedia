-- Prove2me | Theorems.hex_fe.hex_22.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
-- name    : Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:02:18.598604+00:00
-- url     : https://prove2.me/theorems/fe224c1f-fe62-5aa3-99dd-e5ec3681ed53
-- title:
--   Spinor: dual Prod Special Orthogonal Of basis Scaling Linear Equiv eq noncomm Prod two update of base
-- statement:
--   Transporting the basis-diagonal factorization to `SO(W* × W)` factors the corresponding Levi
--   element into canonical determinant-one `2×2` blocks.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2960-L2985
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2960-L2985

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
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]

theorem Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hbase : t i = (Finset.univ.erase i).prod fun j => (t j)⁻¹) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b t) =
      (Finset.univ.erase i).noncommProd
        (fun j =>
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)))
        (by
          intro j hj k hk hjk
          exact
            (basisScalingLinearEquiv_two_update_pairwise
              (K := K) (W := W) (b := b) (i := i) (t := t) hj hk hjk).map
              (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))) := by sorry
