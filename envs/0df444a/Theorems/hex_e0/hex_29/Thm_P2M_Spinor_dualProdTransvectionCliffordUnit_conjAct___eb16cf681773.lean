-- Prove2me | Theorems.hex_e0.hex_29.Thm_P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___eb16cf681773
-- name    : P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___eb16cf681773
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:00:55.110474+00:00
-- url     : https://prove2.me/theorems/e029d56a-abad-5944-9f40-6823f23e5557
-- title:
--   P2 M Spinor dual Prod Transvection Clifford Unit conj Act   eb16cf681773: P2 M Spinor dual Prod Transvection Clifford Unit conj Act   eb16cf681773
-- statement:
--   Conjugation by the explicit unipotent Clifford unit `1 + ι(δ,0)ι(0,w)` realizes the transported
--   hyperbolic transvection on vectors. Later theorems package spin-group membership under the
--   orthogonal-normalization hypotheses needed for the finite-basis Levi image results.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2059-L2179
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L2059-L2179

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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
omit [Invertible (2 : K)]

theorem P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___eb16cf681773
    (δ : Module.Dual K W) (w : W) (hδ : δ w = 0)
    (d : Module.Dual K W) (u : W) :
    ConjAct.toConjAct
        (dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ) •
          CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d, u) =
      CliffordAlgebra.ι (QuadraticForm.dualProd K W) (d + (d w : K) • δ, u - (δ u : K) • w) := by sorry

alias «Spinor».«dualProdTransvectionCliffordUnit_conjAct_ι» := P2M_Spinor_dualProdTransvectionCliffordUnit_conjAct___eb16cf681773
