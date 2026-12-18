-- Prove2me | Theorems.hex_f5.hex_4c.Thm_GradDynFPA_theorem_5_1
-- name    : GradDynFPA.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:16.948483+00:00
-- url     : https://prove2.me/theorems/f54c8175-bca5-5e6e-a3cc-43200bb7b850
-- title:
--   Theorem 5.1 — in the first-price auction, buyer 1's bids outside {v₂ − 2, v₂ − 1, v₂} are eliminated by a separable potential and vanish in time average
-- statement:
--   In the discretised first-price auction with complete information, let $N \ge 2$ buyers have positive integer values $v_1 \ge v_2 \ge \dots \ge v_N$ with $v_1 \ge 2$. Let $B'_1 = \{b_1 \in B_1 : b_1 < v_2 - 2\}$ if $v_1 \in \{v_2, v_2 + 1\}$, and $B'_1 = \{b_1 \in B_1 : b_1 \ne v_2\}$ if $v_1 > v_2 + 1$.
--
--   1. **Elimination.** There are $h_1 : \mathbb R^{B_1} \to \mathbb R$ and $h_2 : \mathbb R^{B_2} \to \mathbb R$, each Lipschitz-differentiable and tangential on its simplex, such that for every mixed profile $x$,
--   $$\langle \nabla h_1(x_1), \nabla_1 u_1(x)\rangle + \langle \nabla h_2(x_2), \nabla_2 u_2(x)\rangle \ \ge\ \sum_{b_1 \in B'_1} x_1(b_1),$$
--   i.e. $h(x) = h_1(x_1) + h_2(x_2)$ satisfies (11) for $A'_1 = B'_1$, $A'_i = \emptyset$ ($i \ge 2$).
--   2. **Time average.** There is a constant $C$, depending only on $N$ and $v$, such that whenever buyers 1 and 2 run online gradient ascent for $T \ge 1$ periods with their own positive non-increasing step sizes $\eta_{1t}, \eta_{2t}$ (arbitrary initial points) and buyers $j \ge 3$ play arbitrary mixed strategies,
--   $$\frac1T\sum_{t=1}^T \sum_{b_1 \notin \{v_2 - 2, v_2 - 1, v_2\}} x^t_1(b_1) \ \le\ C\sum_{i=1,2}\Big(\frac{1}{T\eta_{iT}} + \frac1T\sum_{t=1}^T \eta_{it}\Big).$$
--   In particular buyer 1 bids outside $\{v_2 - 2, v_2 - 1, v_2\}$ with time-average probability $o(1)$ whenever $1/\eta_{iT}$ and $\sum_t \eta_{it}$ are $o(T)$.
--
--   Differences from the source:
--   - reading: "may be eliminated via an additively separable potential h(x) = h₁(x₁) + h₂(x₂)" (Definition 7, which requires some A'ᵢ non-empty) → ∃ h₁, h₂ Lipschitz-differentiable and tangential on Δ(B₁), Δ(B₂) whose summed rate of change is ≥ ∑_{b₁ ∈ B'₁} x₁(b₁) on X, without the non-emptiness clause; reason: when v₂ ≤ 2 in case 1, B'₁ = ∅ and the printed claim is trivial (h = 0) but Definition 7's clause would make it false; for B'₁ ≠ ∅ this is exactly Definition 7 (B'₁ ⊊ B₁ always, and tangentiality/Lipschitz-differentiability of h₁(x₁) + h₂(x₂) on the product is that of h₁ and h₂, p. 10)
--   - generalization: "in time-average buyer 1 chooses a bid ∉ {v₂ − 2, v₂ − 1, v₂} with probability o(1)" when 1/η_{iT}, ∑_t η_{it} = o(T) → an explicit bound C ∑_{i=1,2}(1/(Tη_{iT}) + (1/T)∑_t η_{it}) with C depending only on N and v, for every T ≥ 1, every step-size schedule, every initial point and every play of buyers j ≥ 3; reason: the bound is what the proof gives (Proposition 3.1 with the blocks {1}, {2}, p. 13); it implies the o(1) claim for every schedule with the printed o(T) properties
--   - reading: "if buyers 1 and 2 implement online gradient ascent … with non-increasing step sizes" → buyers 1 and 2 have their own step sizes η₁ₜ, η₂ₜ; buyers j ≥ 3 are unconstrained; reason: the source puts no condition on buyers j ≥ 3 and indexes the step sizes by buyer (η_{iT}); the separable potential lets the blocks {1}, {2} use different step sizes (Proposition 3.1, p. 13)
--   - encoding: non-increasing step sizes (p. 7) → positive and non-increasing on t = 1, …, T; reason: 1/η_T appears in every bound, so positivity is implicit; only the T periods enter
--   - encoding: players outside the learning blocks choose mixed strategies arbitrarily, the first iterate is arbitrary → the statement quantifies over every sequence of profiles in X satisfying the OGA recursion for the learners on t = 1, …, T; reason: covers adaptive play of the other players and every initial point
--   - encoding: potentials $h : \times_i\Delta(A_i)\to\mathbb R$ with gradient $\nabla h$ (Definition 6) → real functions on the ambient space, differentiable at every point of the simplex (product), with the ambient gradient computed from the Fréchet derivative; reason: Definition 6 presupposes differentiability; every potential of the paper is a polynomial on the ambient space and the paper computes its ambient partial derivatives
--   - encoding: buyers 1, …, N; bids Bᵢ = {0, …, vᵢ − 1}; b₁ < v₂ − 2; b₁ ∉ {v₂ − 2, v₂ − 1, v₂} → Fin N with buyer 1 = p1 (p1.val = 0) and buyer 2 = p2 (p2.val = 1); bids Fin (v i); b.val + 2 < v₂; b.val + 2 < v₂ ∨ v₂ < b.val; reason: labelling and natural-number arithmetic without truncated subtraction; same sets
-- source:
--   Mete Şeref Ahunbay, Weiqiang Zheng and Tao Lin, Gradient Dynamics in First-Price Auctions: Iterative Strategy Elimination via Cubic Potentials, arXiv:2606.05108v1, Theorem 5.1, p. 19 (PDF 19); proof in Section 5 and Appendix D.5, pp. 19–22 and 38–39

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Definitions.hex_d1.hex_5a.Def_GradDynFPA_fpaUtil

/-!
# Theorem 5.1 — gradient dynamics in the first-price auction

Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Theorem 5.1, p. 19 (PDF 19); proof in Section 5 and
Appendix D.5, pp. 19–22 and 38–39.

Buyers are `Fin N` (buyer 1 is `0`, buyer 2 is `1`); buyer `i` bids in `Fin (v i)`.
-/

namespace GradDynFPA

open Finset

/-- **Theorem 5.1** (arXiv:2606.05108v1, p. 19). In the discretised first-price auction with complete
information, let there be `N ≥ 2` buyers with positive integer values `v₁ ≥ v₂ ≥ ⋯ ≥ v_N` and
`v₁ ≥ 2`. Let `B'₁ = {b₁ ∈ B₁ | b₁ < v₂ − 2}` if `v₁ ∈ {v₂, v₂ + 1}`, and
`B'₁ = {b₁ ∈ B₁ | b₁ ≠ v₂}` if `v₁ > v₂ + 1`.
1. `B'₁` is eliminated via an additively separable potential `h(x) = h₁(x₁) + h₂(x₂)`: there are
   `h₁ : ℝ^{B₁} → ℝ`, `h₂ : ℝ^{B₂} → ℝ`, Lipschitz-differentiable and tangential on their simplices,
   with `⟨∇h₁(x₁), ∇₁u₁(x)⟩ + ⟨∇h₂(x₂), ∇₂u₂(x)⟩ ≥ ∑_{b₁ ∈ B'₁} x₁(b₁)` for every mixed profile `x`
   (condition (11) for `A'₁ = B'₁`, `A'ᵢ = ∅` for `i ≥ 2`).
2. There is a constant `C` (depending only on `N` and `v`) such that whenever buyers 1 and 2 run
   online gradient ascent for `T ≥ 1` periods with their own positive non-increasing step sizes
   `η₁ₜ`, `η₂ₜ` and buyers `j ≥ 3` play arbitrarily, the time-average probability that buyer 1 bids
   `b₁ ∉ {v₂ − 2, v₂ − 1, v₂}` is at most `C ∑_{i=1,2} (1/(T η_{iT}) + (1/T) ∑_{t ≤ T} η_{it})`;
   in particular it is `o(1)` when `1/η_{iT}` and `∑_t η_{it}` are `o(T)`. -/
theorem theorem_5_1 (N : ℕ) (hN : 2 ≤ N) (v : Fin N → ℕ) (hv : ∀ i, 1 ≤ v i)
    (hmono : Antitone v) (p1 p2 : Fin N) (hp1 : p1.val = 0) (hp2 : p2.val = 1)
    (hv1 : 2 ≤ v p1)
    (B1' : Finset (Fin (v p1)))
    (hB1' : B1' = if v p1 ≤ v p2 + 1
      then univ.filter (fun b : Fin (v p1) => b.val + 2 < v p2)
      else univ.filter (fun b : Fin (v p1) => b.val ≠ v p2)) :
    (∃ (h1 : (Fin (v p1) → ℝ) → ℝ) (h2 : (Fin (v p2) → ℝ) → ℝ),
      LipschitzDifferentiableS h1 ∧ IsTangentialS h1 ∧
      LipschitzDifferentiableS h2 ∧ IsTangentialS h2 ∧
      ∀ x ∈ mixedProfiles (fun i => Fin (v i)),
        ∑ b ∈ B1', x p1 b ≤
          dotp (vgrad h1 (x p1)) (utilGrad (fpaUtil v) p1 x) +
            dotp (vgrad h2 (x p2)) (utilGrad (fpaUtil v) p2 x)) ∧
    (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → ∀ (η : Fin 2 → ℕ → ℝ) (x : ℕ → Profile (fun i => Fin (v i))),
      IsOGARun (fpaUtil v) (fpaBlocks N) η T x →
        (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T,
            ∑ b ∈ univ.filter (fun b : Fin (v p1) =>
              b.val + 2 < v p2 ∨ v p2 < b.val), x t p1 b ≤
          C * ∑ k : Fin 2, (1 / ((T : ℝ) * η k T) + (1 / (T : ℝ)) * ∑ t ∈ Icc 1 T, η k t)) := by sorry

end GradDynFPA
