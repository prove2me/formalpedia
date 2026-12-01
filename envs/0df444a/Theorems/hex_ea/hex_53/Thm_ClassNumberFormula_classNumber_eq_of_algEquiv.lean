-- Prove2me | Theorems.hex_ea.hex_53.Thm_ClassNumberFormula_classNumber_eq_of_algEquiv
-- name    : ClassNumberFormula.classNumber_eq_of_algEquiv
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:10.483329+00:00
-- url     : https://prove2.me/theorems/ea538a1b-d26d-5b4f-a87d-e64342af2eaa
-- title:
--   The class number is an isomorphism invariant of number fields
-- statement:
--   If $K$ and $K'$ are isomorphic number fields, they have the same class
--   number: a $\mathbb{Q}$-algebra equivalence restricts to a ring equivalence of the
--   rings of integers, transports fractional ideals, and hence induces an equivalence
--   of ideal class groups.
--
--   This is the transport step that lets the forms–classes bridge, proved for the
--   concrete model $\mathbb{Q}(\sqrt{m})$, conclude for an arbitrary quadratic field
--   of the same discriminant.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem classNumber_eq_of_algEquiv (K K' : Type*) [Field K] [NumberField K]
    [Field K'] [NumberField K'] (e : K ≃ₐ[ℚ] K') :
    NumberField.classNumber K = NumberField.classNumber K' := by sorry

end ClassNumberFormula
