-- Prove2me | Theorems.hex_e3.hex_66.Thm_Spinor_negativeHalfSpinorModule_finrank
-- name    : Spinor.negativeHalfSpinorModule_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:19.587603+00:00
-- url     : https://prove2.me/theorems/e36669bb-cbdd-5637-a75e-f50bddeda580
-- title:
--   Spinor: negative Half Spinor Module finrank
-- statement:
--   Top-level dimension formula for the canonical negative half-spin module in positive split
--   rank.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2599-L2606
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2599-L2606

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

theorem Spinor.negativeHalfSpinorModule_finrank (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) (hW : 0 < Q.wittIndex) :
    Module.finrank K (negativeHalfSpinorModule (K := K) Q) =
      2 ^ (Module.finrank K V / 2 - 1) := by sorry
