-- Prove2me | Theorems.hex_e2.hex_2e.Thm_Spinor_negativeWittCliffordModule_isSimple
-- name    : Spinor.negativeWittCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:00.768445+00:00
-- url     : https://prove2.me/theorems/e22e6c7b-6ca8-5dde-a64c-ae1965983ced
-- title:
--   Spinor: negative Witt Clifford Module is Simple
-- statement:
--   For positive Witt index, the negative-chiral half of the canonical Witt model is simple under
--   the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1764-L1770
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1764-L1770

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.negativeWittCliffordModule_isSimple (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (hW : 0 < Module.finrank K Q.wittSubspace) :
    letI := negativeWittCliffordModule (K := K) Q e
    IsSimpleModule (CliffordAlgebra.even Q) (negativeWittExterior (K := K) Q) := by sorry
