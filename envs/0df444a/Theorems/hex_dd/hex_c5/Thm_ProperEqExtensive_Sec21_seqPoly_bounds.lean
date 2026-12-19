-- Prove2me | Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds
-- name    : ProperEqExtensive.Sec21.seqPoly_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:38:35.88467+00:00
-- url     : https://prove2.me/theorems/ddc5702a-dc51-572e-ae5c-cf402bc46736
-- title:
--   Sequence-form strategies lie in $[0,1]$ and decrease along the tree
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form strategy set of a tree-form decision problem, described by the linear constraints of Romanovskii and von Stengel:
--
--   $$x[\varnothing]=1,\qquad x[p_j]=\sum_{a\in A_j}x[ja]\ \ (j\in\mathcal J),\qquad x[\sigma]\ge0\ \ (\sigma\in\Sigma).$$
--
--   Then every $x\in X$ satisfies $0\le x[\sigma]\le1$ for all sequences $\sigma$, and $x$ is monotone along the tree: if $\tau\succeq\sigma$ ($\tau$ lies on the root-to-$\sigma$ path), then $x[\sigma]\le x[\tau]$.
--
--   In behavioural terms, $x[\sigma]=\prod_{ja\preceq\sigma}\beta(a\mid j)$ is a product of probabilities (Section 2.1 of the paper), so it can only shrink along a path and never exceeds $x[\varnothing]=1$. These bounds are what make $X$ a subset of the unit cube, the domain $[0,1]^d$ of the circuits in Lemmas 5.4 and 5.5.
--
--   **Formalization Note** $X$ is `TFDP.seqPoly`. The ancestor relation $\tau\succeq\sigma$ is `TFDP.Anc τ σ`, the reflexive–transitive closure of the parent relation.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 6 (PDF p. 8): sequence form x_i[σ] = ∏_{ja⪯σ} β_i(a|j) and the constraints x_i[∅]=1, x_i[p_j]=∑_{a∈A_j} x_i[ja], x_i[σ]≥0; used for the domain [0,1]^d in Lemmas 5.4–5.5.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem seqPoly_bounds (T : TFDP) (x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) :
    (∀ σ, 0 ≤ x σ ∧ x σ ≤ 1) ∧ ∀ b τ, T.Anc b τ → x τ ≤ x b := by sorry

end ProperEqExtensive.Sec21
