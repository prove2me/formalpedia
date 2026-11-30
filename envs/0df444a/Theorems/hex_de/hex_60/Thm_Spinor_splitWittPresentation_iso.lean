-- Prove2me | Theorems.hex_de.hex_60.Thm_Spinor_splitWittPresentation_iso
-- name    : Spinor.splitWittPresentation_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:29:01.01162+00:00
-- url     : https://prove2.me/theorems/de605333-23b3-5218-92c2-4028826c99d4
-- title:
--   Spinor: split Witt Presentation iso
-- statement:
--   The Spinor construction uses the split Witt Presentation iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1862-L1865
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1862-L1865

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

theorem Spinor.splitWittPresentation_iso (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    (splitWittPresentation (K := K) Q hQ hsplit).iso =
      QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit := by sorry

attribute [defeq] Spinor.splitWittPresentation_iso
