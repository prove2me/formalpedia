-- Prove2me | Theorems.hex_ee.hex_89.Thm_ProperEqExtensive_Sec22_searchReduces_of_solver
-- name    : ProperEqExtensive.Sec22.searchReduces_of_solver
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:34:57.137346+00:00
-- url     : https://prove2.me/theorems/ee89bb8c-4368-53f2-8c83-34abc654eba0
-- title:
--   Polynomial-time solvable search problems reduce to every search problem
-- statement:
--   This records an elementary fact about the reductions between search problems of Section 2.2.1 of the source: a search problem that can be solved in polynomial time reduces to every search problem.
--
--   Let $R$ and $R'$ be search problems, that is, relations between bit-string instances and bit-string answers. Suppose $S$ is a polynomial-time computable map with
--   $$
--   S(c)\in R(c)\qquad\text{for every instance } c .
--   $$
--   Then $R$ reduces to $R'$ in the sense of Section 2.2.1: there are polynomial-time maps $P$ and $P'$ such that $P'(c,y)\in R(c)$ whenever $y\in R'(P(c))$. One takes $P$ to be the identity and $P'(c,y)=S(c)$.
--
--   In particular, every polynomial-time solvable total search problem lies in each of the classes PPAD, PLS, CLS and FIXP$_a$ as defined in Definitions 2.7 and 2.8.
--
--   **Formalization Note** The pair $(c,y)$ is the alphabet-tagged string `pairCode c y`, and polynomial time is `CookPvsNP.PolyTimeComputable`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.1 (search problems and reductions, PDF p. 8), Definitions 2.7-2.8.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem searchReduces_of_solver (R R' : SearchProblem) (S : List Bool → List Bool)
    (hS : CookPvsNP.PolyTimeComputable S) (hsol : ∀ c, S c ∈ R c) : SearchReduces R R' := by sorry

end ProperEqExtensive.Sec22
