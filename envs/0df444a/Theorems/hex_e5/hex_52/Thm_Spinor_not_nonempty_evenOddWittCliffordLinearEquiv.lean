-- Prove2me | Theorems.hex_e5.hex_52.Thm_Spinor_not_nonempty_evenOddWittCliffordLinearEquiv
-- name    : Spinor.not_nonempty_evenOddWittCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:59.629537+00:00
-- url     : https://prove2.me/theorems/e552a3be-6407-5ab2-a8dd-a80af35c8227
-- title:
--   Spinor: not nonempty even Odd Witt Clifford Linear Equiv
-- statement:
--   The chosen even and odd halves of the canonical Witt model are inequivalent under the even
--   Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1744-L1751
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1744-L1751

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

theorem Spinor.not_nonempty_evenOddWittCliffordLinearEquiv (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    letI := evenWittCliffordModule (K := K) Q e
    letI := oddWittCliffordModule (K := K) Q e
    ¬ Nonempty
      (evenWittExterior (K := K) Q ≃ₗ[CliffordAlgebra.even Q] oddWittExterior (K := K) Q) := by sorry
