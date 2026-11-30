-- Prove2me | Theorems.hex_ec.hex_e5.Thm_ClassNumberFormula_discr_squarefree_of_one_mod_four_of_finrank_two
-- name    : ClassNumberFormula.discr_squarefree_of_one_mod_four_of_finrank_two
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:23:12.978728+00:00
-- url     : https://prove2.me/theorems/ece53eeb-d992-528f-af32-722a1616fcfd
-- title:
--   Quadratic discriminants $\equiv 1\pmod{4}$ are squarefree
-- statement:
--   Let $K/\mathbb{Q}$ be quadratic with field discriminant $D_K$. If $D_K\equiv 1\pmod{4}$, then $D_K$ is squarefree.
--
--   This is the squarefree half of the classical characterisation of discriminants of quadratic fields: when the ring of integers is $\mathbb{Z}[(1+\sqrt{d})/2]$ for squarefree $d\equiv 1\pmod{4}$, one has $D_K=d$.
--
--   **Formalization Note** Sibling of the $D_K=4m$ case; together with $D_K\neq 1$ they assemble `IsFundamentalDiscriminant`.
-- source:
--   Davenport, Multiplicative Number Theory, GTM 74, Ch.6; Marcus, Number Fields, Ch.2 (integral bases of quadratic fields); Wikipedia Fundamental discriminant

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem discr_squarefree_of_one_mod_four_of_finrank_two (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (h : discr K % 4 = 1) :
    Squarefree (discr K) := by sorry

end ClassNumberFormula
