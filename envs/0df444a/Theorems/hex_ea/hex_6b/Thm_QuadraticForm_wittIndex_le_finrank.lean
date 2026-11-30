-- Prove2me | Theorems.hex_ea.hex_6b.Thm_QuadraticForm_wittIndex_le_finrank
-- name    : QuadraticForm.wittIndex_le_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:57:16.237489+00:00
-- url     : https://prove2.me/theorems/ea6bbcf7-957c-5483-b35e-24464bd18d84
-- title:
--   Quadratic Form: witt Index le finrank
-- statement:
--   The Quadratic Form construction uses the witt Index le finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L90-L97
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/WittDecomp.lean#L90-L97

import Definitions.hex_13.hex_58.Def_Spinor_Isotropic
import Definitions.hex_2d.hex_ba.Def_Spinor_WittDecomp
set_option autoImplicit false
open QuadraticForm
open Classical
set_option linter.unusedSectionVars false
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem QuadraticForm.wittIndex_le_finrank (Q : QuadraticForm K V) :
    Q.wittIndex ≤ Module.finrank K V := by sorry
