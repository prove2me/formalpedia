-- Prove2me | Theorems.hex_db.hex_67.Thm_ClassNumberFormula_kronecker_dirichlet_isPrimitive_of_fundamental
-- name    : ClassNumberFormula.kronecker_dirichlet_isPrimitive_of_fundamental
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T14:06:38.579056+00:00
-- url     : https://prove2.me/theorems/db674196-c37a-5554-b98b-f5373301633d
-- title:
--   Kronecker character of a fundamental discriminant is primitive
-- statement:
--   Let $d$ be a fundamental discriminant with $|d|>2$, and let $\chi$ be a Dirichlet character modulo $|d|$ agreeing with the Kronecker symbol. Then $\chi$ is primitive:
--
--   $$
--   \mathfrak f(\chi)=|d|.
--   $$
--
--   **Formalization Note** Equivalent to `conductor_kronecker_eq_natAbs_of_fundamental` via Mathlib `IsPrimitive`. Packaged to match Mathlib's `IsPrimitive` API for transport.
-- source:
--   CNF e10; hexagon:2611.01108v1; Mathlib IsPrimitive/conductor; WORMHOLE conductor leaf

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField DirichletCharacter

namespace ClassNumberFormula

theorem kronecker_dirichlet_isPrimitive_of_fundamental (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    DirichletCharacter.IsPrimitive χ := by sorry

end ClassNumberFormula
