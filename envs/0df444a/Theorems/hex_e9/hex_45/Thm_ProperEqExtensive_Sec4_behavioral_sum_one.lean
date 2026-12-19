-- Prove2me | Theorems.hex_e9.hex_45.Thm_ProperEqExtensive_Sec4_behavioral_sum_one
-- name    : ProperEqExtensive.Sec4.behavioral_sum_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:52:41.02371+00:00
-- url     : https://prove2.me/theorems/e945d40e-e684-52e0-9a78-776dec753b3b
-- title:
--   Equation (5): behavioral strategies $\beta_x(a|j)=x[ja]/x[p_j]$ are distributions
-- statement:
--   Let $T$ be a tree-form decision problem with sequence-form polytope $X$:
--
--   $$x[\emptyset]=1,\qquad x[p_j]=\sum_{a\in A_j}x[ja],\qquad x\ge0 .$$
--
--   Let $x\in X$ and let $j$ be a decision point whose parent sequence has positive mass, $x[p_j]>0$. Then the behavioral strategy
--
--   $$\beta_x(a\,|\,j)=\frac{x[ja]}{x[p_j]}$$
--
--   of equation (5) is a probability distribution over the actions $A_j$:
--
--   $$\sum_{a\in A_j}\beta_x(a\,|\,j)=1,\qquad \beta_x(a\,|\,j)\ge0 .$$
--
--   This is the standard passage from sequence form to behavioral strategies used in the proof of Theorem 4.2. There the distribution $\lambda$ over pure strategies is defined as the product of these local probabilities along each pure strategy (equation (5)).
--
--   **Formalization Note** The actions of $j$ are the sequences in `T.acts j`, and the parent sequence $p_j$ is `T.parent j`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), equation (5), p. 11 (PDF p. 13), with the sequence-form constraints of Section 2.1, p. 6.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem behavioral_sum_one (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (j : Fin T.k)
    (hpos : 0 < x (T.parent j)) :
    (∑ σ ∈ T.acts j, x σ / x (T.parent j)) = 1 ∧ ∀ σ ∈ T.acts j, 0 ≤ x σ / x (T.parent j) := by sorry

end ProperEqExtensive.Sec4
