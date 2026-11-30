-- Prove2me | Theorems.hex_fd.hex_05.Thm_Spinor_not_nonempty_evenOddSplitWittCliffordLinearEquiv
-- name    : Spinor.not_nonempty_evenOddSplitWittCliffordLinearEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:34:10.840016+00:00
-- url     : https://prove2.me/theorems/fd0541b5-ea5a-5731-b6c7-efea14242407
-- title:
--   Spinor: not nonempty even Odd Split Witt Clifford Linear Equiv
-- statement:
--   In split rank, the chosen even and odd halves of the canonical Witt model are inequivalent
--   under the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2111-L2118
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2111-L2118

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

theorem Spinor.not_nonempty_evenOddSplitWittCliffordLinearEquiv (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := evenSplitWittCliffordModule (K := K) Q hQ hsplit
    letI := oddSplitWittCliffordModule (K := K) Q hQ hsplit
    ¬ Nonempty
      (evenWittExterior (K := K) Q ≃ₗ[CliffordAlgebra.even Q] oddWittExterior (K := K) Q) := by sorry
