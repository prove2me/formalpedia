-- Prove2me | Theorems.hex_f0.hex_2b.Thm_Spinor_cliffordInvertibleVectorNormUnit_sq_spinorNormClass_eq_one
-- name    : Spinor.cliffordInvertibleVectorNormUnit_sq_spinorNormClass_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:45.313131+00:00
-- url     : https://prove2.me/theorems/f02b31f2-d861-5e74-a1f9-987a7162f8a0
-- title:
--   Spinor: clifford Invertible Vector Norm Unit sq spinor Norm Class eq one
-- statement:
--   The Spinor construction uses the clifford Invertible Vector Norm Unit sq spinor Norm Class eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L269-L274
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L269-L274

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.cliffordInvertibleVectorNormUnit_sq_spinorNormClass_eq_one
    (Q : QuadraticForm R M) (m : InvertibleQuadraticVector Q) :
    ((cliffordInvertibleVectorNormUnit Q m ^ 2 : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) = 1 := by sorry
