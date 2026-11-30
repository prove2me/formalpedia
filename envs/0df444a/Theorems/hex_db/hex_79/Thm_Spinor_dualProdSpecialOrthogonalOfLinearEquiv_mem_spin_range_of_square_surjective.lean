-- Prove2me | Theorems.hex_db.hex_79.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective
-- name    : Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:16.122766+00:00
-- url     : https://prove2.me/theorems/db796014-7da2-52a6-a017-92440c2f5896
-- title:
--   Spinor: dual Prod Special Orthogonal Of Linear Equiv mem spin range of square surjective
-- statement:
--   If every unit is a square, then every Levi element lies in the spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5080-L5092
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5080-L5092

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

theorem Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2))
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K) e ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
