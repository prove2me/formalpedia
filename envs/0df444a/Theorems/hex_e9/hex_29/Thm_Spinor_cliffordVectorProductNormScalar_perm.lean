-- Prove2me | Theorems.hex_e9.hex_29.Thm_Spinor_cliffordVectorProductNormScalar_perm
-- name    : Spinor.cliffordVectorProductNormScalar_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:36.043231+00:00
-- url     : https://prove2.me/theorems/e929cfc7-4ed7-5935-b62d-fea362cb1c4f
-- title:
--   Spinor: clifford Vector Product Norm Scalar perm
-- statement:
--   The Spinor construction uses the clifford Vector Product Norm Scalar perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L86-L90
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L86-L90

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProductNormScalar_perm (Q : QuadraticForm R M)
    {l₁ l₂ : List M} (h : l₁.Perm l₂) :
    cliffordVectorProductNormScalar Q l₁ = cliffordVectorProductNormScalar Q l₂ := by sorry
