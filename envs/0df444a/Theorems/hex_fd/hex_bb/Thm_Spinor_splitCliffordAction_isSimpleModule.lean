-- Prove2me | Theorems.hex_fd.hex_bb.Thm_Spinor_splitCliffordAction_isSimpleModule
-- name    : Spinor.splitCliffordAction_isSimpleModule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:53.278779+00:00
-- url     : https://prove2.me/theorems/fdbbe5c9-ec61-5a07-8d58-dc904e3f8dcd
-- title:
--   Spinor: split Clifford Action is Simple Module
-- statement:
--   Because the split chosen-model Clifford action hits the full endomorphism algebra of `⋀W`, the
--   split `Cl(W* × W)`-module `⋀W` is simple.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1513-L1534
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1513-L1534

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]

theorem Spinor.splitCliffordAction_isSimpleModule (W : Submodule K V) :
    IsSimpleModule (CliffordAlgebra (QuadraticForm.dualProd K W))
      (IsotropicExteriorModel (K := K) W) := by sorry
