-- Prove2me | Theorems.hex_ee.hex_2a.Thm_Spinor_not_nonempty_evenOddHyperbolicCliffordLinearEquiv
-- name    : Spinor.not_nonempty_evenOddHyperbolicCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:36.194807+00:00
-- url     : https://prove2.me/theorems/ee2a1dc3-0971-5fcc-b261-883f02f81ff0
-- title:
--   Spinor: not nonempty even Odd Hyperbolic Clifford Linear Equiv
-- statement:
--   The chosen even and odd halves attached to an explicit hyperbolic presentation are inequivalent
--   as modules over the even Clifford algebra.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L580-L616
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L580-L616

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}

theorem Spinor.not_nonempty_evenOddHyperbolicCliffordLinearEquiv [FiniteDimensional K V]
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    letI := evenHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    letI := oddHyperbolicCliffordModule (K := K) (Q := Q) (W := W) e
    ¬ Nonempty
      (evenExteriorSubmodule (K := K) W ≃ₗ[CliffordAlgebra.even Q]
        oddExteriorSubmodule (K := K) W) := by sorry
