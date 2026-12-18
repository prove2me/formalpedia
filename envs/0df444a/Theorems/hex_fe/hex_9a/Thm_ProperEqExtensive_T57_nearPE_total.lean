-- Prove2me | Theorems.hex_fe.hex_9a.Thm_ProperEqExtensive_T57_nearPE_total
-- name    : ProperEqExtensive.T57.nearPE_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:25:10.859402+00:00
-- url     : https://prove2.me/theorems/fe9a36a7-7b25-59fd-8c67-e117f52ec5a4
-- title:
--   Theorem 5.7 (totality): the near-proper-equilibrium problem is total
-- statement:
--   For every class $\mathcal C$ of extensive-form games, the search problem of computing a $\delta$-near normal-form proper equilibrium of a game in $\mathcal C$ is total: for every input string, either it is not of the form $\langle \Gamma \rangle \langle \delta\rangle$ with $\Gamma \in \mathcal C$ and rational $\delta > 0$ (then every string is a solution), or there is a rational profile $x$ with
--
--   $$
--   \|x - x^*\|_2 \le \delta
--   $$
--
--   for some exact normal-form proper equilibrium $x^*$ of $\Gamma$.
--
--   This is the totality requirement in clauses (1), (3) and (4) of Theorem 5.7.
--
--   **Formalization Note** Search problems, reductions and the classes are those of the mission's definition files: a reduction is a pair of polynomial-time (one-tape Turing machine) maps $P$, $P'$ such that $P'(x,y)$ is a solution of $x$ whenever $y$ is a solution of $P(x)$; no efficient verification of solutions is required (Remark 2.9).
-- source:
--   arXiv:2602.10096v1 (Brian Hu Zhang et al., The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7, p. 15 (PDF p. 17), with Remark 2.9 and §2.2.2

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.T57

open ProperEqExtensive

theorem nearPE_total (C : EFG → Prop) : (nearPEProblem C).Total := by sorry

end ProperEqExtensive.T57
