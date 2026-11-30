-- Prove2me | Theorems.hex_fd.hex_d6.Thm_Spinor_cliffordVectorProduct_append
-- name    : Spinor.cliffordVectorProduct_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:54:36.903217+00:00
-- url     : https://prove2.me/theorems/fdd6e49a-1f4e-5335-9641-5e730e771cb7
-- title:
--   Spinor: clifford Vector Product append
-- statement:
--   The Spinor construction uses the clifford Vector Product append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L61-L64
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L61-L64

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordVectorProduct_append (Q : QuadraticForm R M) (l₁ l₂ : List M) :
    cliffordVectorProduct Q (l₁ ++ l₂) =
      cliffordVectorProduct Q l₁ * cliffordVectorProduct Q l₂ := by sorry
