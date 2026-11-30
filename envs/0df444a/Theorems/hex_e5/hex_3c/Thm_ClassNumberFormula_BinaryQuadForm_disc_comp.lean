-- Prove2me | Theorems.hex_e5.hex_3c.Thm_ClassNumberFormula_BinaryQuadForm_disc_comp
-- name    : ClassNumberFormula.BinaryQuadForm.disc_comp
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.398732+00:00
-- url     : https://prove2.me/theorems/e53cb825-5a7d-5086-ae1c-30cef0201338
-- title:
--   The discriminant of a form is invariant under substitution
-- statement:
--   Substituting variables by a determinant-$1$ matrix does not change the
--   discriminant of a binary quadratic form: in general
--   $\operatorname{disc}(f \circ \gamma) = (\det \gamma)^2 \operatorname{disc} f$,
--   and $\det \gamma = 1$.
--
--   This is what makes the discriminant — and hence the set of forms of a fixed
--   discriminant — an invariant of a proper equivalence class.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.disc_comp (f : BinaryQuadForm)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.comp γ).disc = f.disc := by sorry

end ClassNumberFormula
