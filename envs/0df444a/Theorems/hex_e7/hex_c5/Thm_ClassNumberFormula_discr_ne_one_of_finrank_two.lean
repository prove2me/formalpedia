-- Prove2me | Theorems.hex_e7.hex_c5.Thm_ClassNumberFormula_discr_ne_one_of_finrank_two
-- name    : ClassNumberFormula.discr_ne_one_of_finrank_two
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:23:21.061385+00:00
-- url     : https://prove2.me/theorems/e7c56231-abc5-4366-be56-2531a984a061
-- title:
--   Quadratic field discriminants are not $1$
-- statement:
--   Let $K/\mathbb{Q}$ be a quadratic number field, so $[K:\mathbb{Q}]=2$. Then the absolute discriminant satisfies $D_K\neq 1$.
--
--   This is the first clause in the definition of a fundamental discriminant. It follows from the Hermite–Minkowski lower bound $|D_K|>2$ for any number field other than $\mathbb{Q}$.
--
--   **Formalization Note** Uses Mathlib `NumberField.abs_discr_gt_two` with the hypothesis `1 < Module.finrank ℚ K` obtained from $[K:\mathbb{Q}]=2$.
-- source:
--   Davenport, Multiplicative Number Theory, GTM 74, Ch.6 (fundamental discriminants); Mathlib NumberField.abs_discr_gt_two; Wikipedia Fundamental discriminant

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem discr_ne_one_of_finrank_two (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    discr K ≠ 1 := by sorry

end ClassNumberFormula
