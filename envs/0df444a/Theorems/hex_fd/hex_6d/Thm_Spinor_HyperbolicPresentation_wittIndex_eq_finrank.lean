-- Prove2me | Theorems.hex_fd.hex_6d.Thm_Spinor_HyperbolicPresentation_wittIndex_eq_finrank
-- name    : Spinor.HyperbolicPresentation.wittIndex_eq_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:58.337606+00:00
-- url     : https://prove2.me/theorems/fd6d7ccb-adec-5c42-9fa7-70a605451eb6
-- title:
--   Hyperbolic Presentation: witt Index eq finrank
-- statement:
--   Any explicit hyperbolic presentation computes the Witt index.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L188-L190
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L188-L190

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
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.HyperbolicPresentation.wittIndex_eq_finrank [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    Q.wittIndex = Module.finrank K P.W := by sorry
