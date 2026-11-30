-- Prove2me | Theorems.hex_e1.hex_3f.Thm_Spinor_negativeHalfSpinorModule_eq_ambient_negativeChiral
-- name    : Spinor.negativeHalfSpinorModule_eq_ambient_negativeChiral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:00.836322+00:00
-- url     : https://prove2.me/theorems/e13fcf14-f97c-56f7-aaf7-318eda2d9b27
-- title:
--   Spinor: negative Half Spinor Module eq ambient negative Chiral
-- statement:
--   The canonical chosen-model negative half-spin module `S⁻ = negativeHalfSpinorModule Q` is,
--   definitionally, the ambient `negativeChiral` submodule of the zero-form exterior-algebra spinor
--   module on `Q.wittSubspace`. This is the split-rank identification of the chosen odd summand with
--   the ambient chiral module `S⁻` (see `ROADMAP.md` §3.2).
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2658-L2661
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2658-L2661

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

theorem Spinor.negativeHalfSpinorModule_eq_ambient_negativeChiral (Q : QuadraticForm K V) :
    negativeHalfSpinorModule (K := K) Q =
      negativeChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) := by sorry
