-- Prove2me | Theorems.hex_ed.hex_f2.Thm_Spinor_wittHyperbolicCliffordAction_injective
-- name    : Spinor.wittHyperbolicCliffordAction_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:04.300388+00:00
-- url     : https://prove2.me/theorems/edf204b2-3671-5edc-a2ef-bafa71fcdb78
-- title:
--   Spinor: witt Hyperbolic Clifford Action injective
-- statement:
--   The transported hyperbolic Clifford action on the canonical Witt model is faithful.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2509-L2513
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2509-L2513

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
variable [FiniteDimensional K V]

theorem Spinor.wittHyperbolicCliffordAction_injective (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Function.Injective (wittHyperbolicCliffordAction (K := K) Q e) := by sorry
