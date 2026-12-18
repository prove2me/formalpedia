-- Prove2me | Theorems.hex_f0.hex_3c.Thm_GradDynFPA_proposition_D_3
-- name    : GradDynFPA.proposition_D_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:34.305876+00:00
-- url     : https://prove2.me/theorems/f03ca759-26c9-58f8-aaa8-82f85683a7c7
-- title:
--   Proposition D.3 — when v₁ = v₂ + 1, buyer 1's bid v₂ − 2 (and, if v₃ = v₂, also v₂ − 1) is eliminated by a separable potential
-- statement:
--   Let $N \ge 2$ buyers have positive integer values $v_1 \ge \dots \ge v_N$ with $v_1 = v_2 + 1$, and consider the subgame left by Theorem 5.1, in which buyer 1 bids in $\{b_1 \in B_1 : b_1 \ge v_2 - 2\}$ and buyer $j \ge 2$ in $B_j$.
--   1. If $N = 2$, or $N > 2$ and $v_3 < v_2$, there are $h_1, h_2$, Lipschitz-differentiable and tangential on the subgame's simplices of buyers 1 and 2, with $\sum_{i=1,2}\langle \nabla h_i(x_i), \nabla_i u_i(x)\rangle \ge x_1(v_2 - 2)$ for every mixed profile $x$ of the subgame (the right side is $0$ when $v_2 - 2$ is not a bid).
--   2. If $N > 2$ and $v_3 = v_2$, there are $h_1, h_2, h_3$ likewise with $\sum_{i=1,2,3}\langle \nabla h_i(x_i), \nabla_i u_i(x)\rangle \ge x_1(v_2 - 2) + x_1(v_2 - 1)$ (counting only actual bids).
--
--   Differences from the source:
--   - reading: "buyer 1's bid v₂ − 2 may be eliminated" (no subgame named) → the statement is in the subgame left by Theorem 5.1, in which buyer 1 bids b₁ ≥ v₂ − 2; reason: Appendix D.6 opens "where we continue on from Theorem 5.1 to eliminate the remaining bids" (p. 40); the proof checks (11) only on those bids
--   - reading: "may be eliminated via an additively separable potential" (Definition 7, which requires a non-empty eliminated set) → ∃ separable h, each part Lipschitz-differentiable and tangential, with (11) for the named bids, without the non-emptiness clause; reason: for v₂ = 1 the bid v₂ − 2 does not exist and the claim is trivial; otherwise this is Definition 7
--   - encoding: "N = 2 or N > 2 with v₃ < v₂"; "v₂ = v₃" → ∀ p3 with p3.val = 2, v p3 < v p2; ∀ p3 with p3.val = 2, v p3 = v p2 → …; reason: for N = 2 there is no p3, so case 1 holds vacuously in its hypothesis and case 2 is vacuous; same cases
--   - encoding: buyers 1, 2, 3; bids; subgame → p1, p2, p3 : Fin N with values 0, 1, 2; Fin (v i); subtypes {b // b ∈ S i}; reason: labelling only
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Proposition D.3, p. 40 (PDF 40); proof pp. 40–41

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil

/-!
# Proposition D.3 — the edge case `v₁ = v₂ + 1`: eliminating `v₂ − 2` (and `v₂ − 1`)

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Proposition D.3, p. 40 (PDF 40); proof pp. 40–41.

Buyers are `Fin N` (buyer 1 is `0`, buyer 2 is `1`, buyer 3 is `2`). The subgame left by
Theorem 5.1 restricts buyer 1 to the bids `b₁ ≥ v₂ − 2`; every other buyer bids in `Bᵢ`. Its
actions are the subtypes `{b : Fin (v i) // b ∈ S i}`.
-/

namespace GradDynFPA

open Finset

/-- **Proposition D.3** (arXiv:2606.05108v1, p. 40). Let `N ≥ 2` buyers have positive integer values
`v₁ ≥ ⋯ ≥ v_N` with `v₁ = v₂ + 1` (the standing case of Appendix D.6), and consider the subgame in
which buyer 1 bids in `{b₁ ∈ B₁ | b₁ ≥ v₂ − 2}` and buyer `j ≥ 2` in `B_j`.
1. If `N = 2`, or `N > 2` and `v₃ < v₂`, buyer 1's bid `v₂ − 2` is eliminated via an additively
   separable potential `h₁(x₁) + h₂(x₂)`: `h₁, h₂` Lipschitz-differentiable and tangential on the
   subgame simplices with `∑_{i=1,2} ⟨∇hᵢ(xᵢ), ∇ᵢuᵢ(x)⟩ ≥ x₁(v₂ − 2)` on the subgame (the right
   side is `0` when `v₂ − 2` is not a bid).
2. If `N > 2` and `v₃ = v₂`, buyer 1's bids `{v₂ − 2, v₂ − 1}` are eliminated via
   `h₁(x₁) + h₂(x₂) + h₃(x₃)` likewise:
   `∑_{i=1,2,3} ⟨∇hᵢ(xᵢ), ∇ᵢuᵢ(x)⟩ ≥ x₁(v₂ − 2) + x₁(v₂ − 1)` (counting only actual bids). -/
theorem proposition_D_3 (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℕ) (hv : ∀ i, 1 ≤ v i)
    (hmono : Antitone v) (p1 p2 : Fin N) (hp1 : p1.val = 0) (hp2 : p2.val = 1)
    (hv12 : v p1 = v p2 + 1)
    (S : ∀ i, Finset (Fin (v i)))
    (hSdef : ∀ i, S i = univ.filter (fun b : Fin (v i) => i ≠ p1 ∨ v p2 ≤ b.val + 2)) :
    ((∀ p3 : Fin N, p3.val = 2 → v p3 < v p2) →
      ∃ (h1 : ({b : Fin (v p1) // b ∈ S p1} → ℝ) → ℝ) (h2 : ({b : Fin (v p2) // b ∈ S p2} → ℝ) → ℝ),
        LipschitzDifferentiableS h1 ∧ IsTangentialS h1 ∧
        LipschitzDifferentiableS h2 ∧ IsTangentialS h2 ∧
        ∀ y ∈ mixedProfiles (fun i => {b : Fin (v i) // b ∈ S i}),
          ∑ b ∈ univ.filter (fun b : {b : Fin (v p1) // b ∈ S p1} => b.1.val + 2 = v p2),
              y p1 b ≤
            dotp (vgrad h1 (y p1)) (utilGrad (subUtil (fpaUtil v) S) p1 y) +
              dotp (vgrad h2 (y p2)) (utilGrad (subUtil (fpaUtil v) S) p2 y)) ∧
    (∀ p3 : Fin N, p3.val = 2 → v p3 = v p2 →
      ∃ (h1 : ({b : Fin (v p1) // b ∈ S p1} → ℝ) → ℝ) (h2 : ({b : Fin (v p2) // b ∈ S p2} → ℝ) → ℝ)
        (h3 : ({b : Fin (v p3) // b ∈ S p3} → ℝ) → ℝ),
        LipschitzDifferentiableS h1 ∧ IsTangentialS h1 ∧
        LipschitzDifferentiableS h2 ∧ IsTangentialS h2 ∧
        LipschitzDifferentiableS h3 ∧ IsTangentialS h3 ∧
        ∀ y ∈ mixedProfiles (fun i => {b : Fin (v i) // b ∈ S i}),
          ∑ b ∈ univ.filter (fun b : {b : Fin (v p1) // b ∈ S p1} =>
              b.1.val + 2 = v p2 ∨ b.1.val + 1 = v p2), y p1 b ≤
            dotp (vgrad h1 (y p1)) (utilGrad (subUtil (fpaUtil v) S) p1 y) +
              dotp (vgrad h2 (y p2)) (utilGrad (subUtil (fpaUtil v) S) p2 y) +
              dotp (vgrad h3 (y p3)) (utilGrad (subUtil (fpaUtil v) S) p3 y)) := by sorry

end GradDynFPA
