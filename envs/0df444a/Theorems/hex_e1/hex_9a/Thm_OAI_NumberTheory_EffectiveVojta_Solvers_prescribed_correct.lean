-- Prove2me | Theorems.hex_e1.hex_9a.Thm_OAI_NumberTheory_EffectiveVojta_Solvers_prescribed_correct
-- name    : OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:12:38.440381+00:00
-- url     : https://prove2.me/theorems/e19a85d3-6483-5675-b8c5-d301559c860a
-- title:
--   Theorem A — prescribing the constant in positive dimension
-- statement:
--   OpenAI, p. 2: “*If $\dim X > 0$, one may prescribe any integer in place of $C$, allowing $Z$ to change.*” (the last sentence of Theorem A).
--
--   The statement says that one partial recursive function $f$ exists, from pairs of a code and an integer to cuts, such that for every code $u$, every problem $P$ and every element $\alpha$ of its number field, if $u$ encodes $(P, \alpha)$ and the topological Krull dimension of the scheme $X$ of $P$ is positive, then for every integer $C$, $f$ is defined at $(u, C)$ and returns a cut $e$ which solves $(P, \alpha)$ with the constant $C$: the exceptional set of the cut is closed and proper, and the inequality of the goal holds outside it, with this $C$ (see the goal for `Problem`, `Problem.Encoded` and `Problem.Solved`). Unlike the goal, the constant $C$ is any integer, positive or not, and not an output of $f$.
--
--   **Formalization note.** The paper's output $Z$ is a proper closed set *containing $D$*. The Lean cut does not have to contain the support of $D$: the inequality is asserted for the algebraic points outside both $Z$ and the support of $D$. Because $X$ is integral and $D \ne X$, the union of $Z$ and the support of $D$ is again proper and closed, so the points the statement speaks of are exactly the points outside a proper closed set containing $D$; the cut is the paper's $Z$ before $D$ is added. (The paper's $D$ is a divisor on the integral scheme $X$, so $D \ne X$.) “Computable” is read as partial recursive on explicit codes of the data, and the exceptional set is given as a patch together with a polynomial, which is what lets a function return it; the paper itself says that “the algorithm may include the complement of the chart in $Z$”.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri–Lang, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf, p. 2, Theorem A; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveVojta.lean (result family 383), Apache License 2.0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Computability.Partrec
import Std.Tactic.BVDecide.LRAT.Internal.Formula.RupAddResult
import Definitions.hex_a8.hex_3e.Def_VojtaEffective

open CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Solvers

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

set_option synthInstance.maxSize 1000

theorem prescribed_correct :
  ∃ f : Input × ℤ →. Cut, Partrec f ∧
    ∀ u (P : Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X →
      ∀ C : ℤ, ∃ e ∈ f (u, C), P.Solved α e C := by
  sorry

end OAI.NumberTheory.EffectiveVojta.Solvers
