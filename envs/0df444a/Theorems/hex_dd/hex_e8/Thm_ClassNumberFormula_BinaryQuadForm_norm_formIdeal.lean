-- Prove2me | Theorems.hex_dd.hex_e8.Thm_ClassNumberFormula_BinaryQuadForm_norm_formIdeal
-- name    : ClassNumberFormula.BinaryQuadForm.norm_formIdeal
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:45.444885+00:00
-- url     : https://prove2.me/theorems/dde8ab75-af0a-5c58-83b7-22ee02b93e15
-- title:
--   The norm form of the ideal of a form recovers the form
-- statement:
--   For integers $x, y$, the norm of $xa + y\beta$ in $\mathcal{O}_K$ is
--   $a \cdot f(x, y)$, where $f = \langle a, b, c\rangle$ is the form and
--   $\beta = (b + \sqrt{d})/2$: expanding with $\beta + \bar\beta = b$ and
--   $\beta\bar\beta = ac$ gives $a^2x^2 + abxy + acy^2$. So the norm form of the
--   ideal $I(f)$, in its basis $(a, \beta)$, is $a$ times the form $f$ itself —
--   the identity at the heart of the forms–classes correspondence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.norm_formIdeal (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (x y : ℤ) :
    Algebra.norm ℤ (x • (f.a : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) + y • f.betaSub m hf) =
      f.a * f.eval x y := by sorry

end ClassNumberFormula
