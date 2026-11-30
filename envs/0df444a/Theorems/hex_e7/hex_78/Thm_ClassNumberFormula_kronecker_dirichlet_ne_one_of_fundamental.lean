-- Prove2me | Theorems.hex_e7.hex_78.Thm_ClassNumberFormula_kronecker_dirichlet_ne_one_of_fundamental
-- name    : ClassNumberFormula.kronecker_dirichlet_ne_one_of_fundamental
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:16:54.190073+00:00
-- url     : https://prove2.me/theorems/e7787c95-7168-5866-8338-e1bfc16849f7
-- title:
--   Kronecker character of a fundamental discriminant is nonprincipal
-- statement:
--   Let $d$ be a fundamental discriminant with $|d|>2$, and let $\chi$ be a Dirichlet character modulo $|d|$ that agrees with the Kronecker symbol $\bigl(\frac{d}{\cdot}\bigr)$. Then $\chi$ is not the principal character.
--
--   Equivalently, the conductor of $\chi$ equals $|d|$ (rather than $1$). This is the standard fact that the Kronecker character attached to a fundamental discriminant is the primitive real character of that conductor.
--
--   **Formalization Note** Uses platform `IsFundamentalDiscriminant` and `kroneckerSymbol`.
-- source:
--   Mission Class Number Formula; hexagon:2611.01108v1; WORMHOLE e8; Mathlib eq_one_iff_conductor_eq_one

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem kronecker_dirichlet_ne_one_of_fundamental (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    χ ≠ 1 := by sorry

end ClassNumberFormula
