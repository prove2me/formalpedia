-- Prove2me | Theorems.hex_ee.hex_e1.Thm_OAI_SevenEighths_IdealCharacter_norm_ofResidue_le_one
-- name    : OAI.SevenEighths.IdealCharacter.norm_ofResidue_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T04:58:40.06722+00:00
-- url     : https://prove2.me/theorems/eee170b9-2289-4147-8a2f-cbcb92190969
-- title:
--   Ideal Character: norm of Residue le one
-- statement:
--   The Ideal Character construction uses the norm of Residue le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/IdealCharacter.lean#L123-L131
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/IdealCharacter.lean#L123-L131

import Definitions.hex_23.hex_3a.Def_OAI_NumberTheory_DirichletL_ResidueCharacter
import Mathlib.RingTheory.PrincipalIdealDomain
import Definitions.hex_9b.hex_09.Def_OAI_NumberTheory_DirichletL_IdealCharacter
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.IdealCharacter
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open SevenEighths.ConductorPresentation
open Submodule.IsPrincipal
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A]
variable [IsDomain A] [IsPrincipalIdealRing A]

theorem OAI.SevenEighths.IdealCharacter.norm_ofResidue_le_one (M : Ideal A) [Finite (A ⧸ M)]
    (χ : MulChar (A ⧸ M) ℂ) (hχ : UnitInvariant M χ) (I : Ideal A) :
    ‖ofResidue M χ hχ I‖ ≤ 1 := by sorry
