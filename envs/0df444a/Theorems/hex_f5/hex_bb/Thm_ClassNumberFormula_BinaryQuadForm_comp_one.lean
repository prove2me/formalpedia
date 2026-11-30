-- Prove2me | Theorems.hex_f5.hex_bb.Thm_ClassNumberFormula_BinaryQuadForm_comp_one
-- name    : ClassNumberFormula.BinaryQuadForm.comp_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:13.21887+00:00
-- url     : https://prove2.me/theorems/f5bbdbce-bcb8-536b-9802-1a2c78ad2c53
-- title:
--   Substitution by the identity matrix fixes a form
-- statement:
--   The identity substitution leaves every binary quadratic form unchanged.
--   This is the identity law of the substitution action of $SL_2(\mathbb{Z})$ on
--   forms, and gives reflexivity of proper equivalence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.comp_one (f : BinaryQuadForm) : f.comp 1 = f := by sorry

end ClassNumberFormula
