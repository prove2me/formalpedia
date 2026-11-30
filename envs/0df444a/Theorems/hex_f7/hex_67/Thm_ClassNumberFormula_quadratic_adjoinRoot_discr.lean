-- Prove2me | Theorems.hex_f7.hex_67.Thm_ClassNumberFormula_quadratic_adjoinRoot_discr
-- name    : ClassNumberFormula.quadratic_adjoinRoot_discr
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T21:22:15.858236+00:00
-- url     : https://prove2.me/theorems/f76752b8-48a2-5bf7-bff6-3759ed42e5ce
-- title:
--   Discriminant of the quadratic field $\mathbb{Q}(\sqrt{m})$ for squarefree $m$
-- statement:
--   Let $m$ be a squarefree integer, $m \notin \{0, 1\}$, and let
--   $K = \mathbb{Q}(\sqrt{m})$, modelled as `AdjoinRoot` of $X^2 - m$ over $\mathbb{Q}$.
--   Then the discriminant of $K$ is $m$ if $m \equiv 1 \pmod 4$, and $4m$ otherwise:
--   the classical formula $\operatorname{disc} \mathbb{Q}(\sqrt{m}) =
--   m$ or $4m$ according as $m \equiv 1 \pmod 4$ or not. This is the discriminant
--   computation at the heart of the quadratic-field realisation theorem
--   `ClassNumberFormula.exists_quadratic_field_discr_eq_of_fundamental`.
-- source:
--   Standard algebraic number theory: discriminant of a quadratic field; see e.g. Narkiewicz, Elementary and Analytic Theory of Algebraic Numbers, Ch. 2, or Marcus, Number Fields, Ch. 2.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem quadratic_adjoinRoot_discr (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    discr (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then m else 4 * m) := by sorry

end ClassNumberFormula
