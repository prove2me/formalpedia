-- Prove2me | Theorems.hex_f5.hex_29.Thm_ClassNumberFormula_not_factorsThrough_proper_of_fund_one_mod_four
-- name    : ClassNumberFormula.not_factorsThrough_proper_of_fund_one_mod_four
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T14:16:40.148157+00:00
-- url     : https://prove2.me/theorems/f52970bd-66d6-5659-b679-ccbf04c25037
-- title:
--   Squarefree $d\equiv1\pmod4$: Kronecker character does not factor through a proper divisor
-- statement:
--   Let $d\neq1$ be a squarefree integer with $d\equiv1\pmod4$ and $|d|>2$, and let $\chi$ be a Dirichlet character modulo $|d|$ agreeing with the Kronecker symbol. Then $\chi$ does not factor through any proper divisor of $|d|$.
--
--   This is the $d\equiv1\pmod4$ case of primitivity of the Kronecker character of a fundamental discriminant.
--
--   **Formalization Note** Uses platform `kroneckerSymbol` and Mathlib `FactorsThrough`.
-- source:
--   CNF e10; hexagon:2611.01108v1; case-split IsFundamentalDiscriminant

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField DirichletCharacter

namespace ClassNumberFormula

theorem not_factorsThrough_proper_of_fund_one_mod_four (d : ℤ)
    (hd : 2 < |d|) (h1 : d ≠ 1) (hmod : d % 4 = 1) (hsq : Squarefree d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ))
    (m : ℕ) (hm : m ∣ d.natAbs) (hm_lt : m < d.natAbs) :
    ¬ DirichletCharacter.FactorsThrough χ m := by sorry

end ClassNumberFormula
