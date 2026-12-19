-- Prove2me | Theorems.hex_f2.hex_a4.Thm_CarbonPricingTraffic_section_7_affine_piecewise_quadratic_costs
-- name    : CarbonPricingTraffic.section_7_affine_piecewise_quadratic_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:06:08.578323+00:00
-- url     : https://prove2.me/theorems/f2a4fc29-20e5-5a8f-a1fc-7c06aeda8270
-- title:
--   Non-separable affine travel times: total travel time is piecewise convex quadratic, carbon revenue piecewise concave quadratic in the price
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the two aggregate quantities studied in the computational part of the paper have a simple exact shape along the equilibrium curve. On every piece, the total travel time is a convex quadratic function of the carbon price, and the carbon revenue is a concave quadratic function.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. It need not be symmetric. Let $g$ be constant externality factors, write $G(x)=\sum_p g_p x_p$, and let $x(\lambda)$ be the unique Wardrop equilibrium at price $\lambda$. There are breakpoints $0=t_0<t_1<\dots<t_n$ with $n\le2\cdot2^{|P|}$ such that $x$ is affine on each piece $[t_{k-1},t_k]$ and on $[t_n,\infty)$. On each of these pieces:
--
--   1. the total travel time
--   $$\Theta(\lambda)=\sum_{p\in P}\tau_p\bigl(x(\lambda)\bigr)\,x_p(\lambda)=a_0+a_1\lambda+a_2\lambda^2\quad\text{with } a_2\ge0;$$
--   2. the carbon revenue
--   $$R(\lambda)=\lambda\,G\bigl(x(\lambda)\bigr)=r_1\lambda+r_2\lambda^2\quad\text{with } r_2\le0 .$$
--
--   Section 6.2 of the paper observes numerically that total travel time usually looks concave in the price on real networks. For affine travel times the curve is convex on every piece, so any concave appearance comes only from the slope changes at the breakpoints, where the equilibrium switches support. Likewise, the revenue $\lambda G(x(\lambda))$ is concave between breakpoints. Its maximum over a piece is therefore an explicit vertex or endpoint.
--
--   **Formalization Note.** The pieces are given by the platform predicate `AffineOnSet` from `Def_CarbonPricingTraffic_PiecewiseAffine`, and the curve is the one from the non-separable piecewise-affinity theorem.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Section 6.2 (p. 36, total emission and total travel time as functions of the price); Theorem 5.1 (p. 27); Lemma 4.1 (p. 25); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: along the equilibrium curve, total travel
time is piecewise convex quadratic and carbon revenue is piecewise concave quadratic** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2,
p. 36: the total emission `G(x(λ))` and the total travel time `∑_{(i,p)} τ_{i,p}(x(λ)) x(λ)_{i,p}`
as functions of the carbon price; Theorem 5.1, p. 27; Lemma 4.1, p. 25; Section 7, p. 40). Let
`τ_p(x) = ∑_q A_{p,q} x_q + b_p` with a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every
nonzero `z`; `A` need not be symmetric) and constant externality factors `g`. Then the
unique-equilibrium curve `x(λ)` has breakpoints `0 = t_0 < … < t_n`, `n ≤ 2 · 2^|P|`, with `x`
affine on each `[t_{k-1}, t_k]` and on `[t_n, ∞)`, and on each of these pieces
1. the total travel time `Θ(λ) = ∑_p τ_p(x(λ)) x_p(λ)` is a quadratic `a₀ + a₁ λ + a₂ λ²` with
   `a₂ ≥ 0` (convex), and
2. the carbon revenue `R(λ) = λ G(x(λ))`, `G(x) = ∑_p g_p x_p`, is a quadratic `r₁ λ + r₂ λ²` with
   `r₂ ≤ 0` (concave). -/
theorem section_7_affine_piecewise_quadratic_costs (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let Θ : ℝ → ℝ := fun l => ∑ p, τ (xf l) p * xf l p
      let R : ℝ → ℝ := fun l => l * N.G1 g0 (xf l)
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        AffineOnSet xf (Set.Ici (t (Fin.last n))) ∧
        (∀ k : Fin n, ∃ a₀ a₁ a₂ r₁ r₂ : ℝ, 0 ≤ a₂ ∧ r₂ ≤ 0 ∧
          ∀ s ∈ Set.Icc (t k.castSucc) (t k.succ),
            Θ s = a₀ + a₁ * s + a₂ * s ^ 2 ∧ R s = r₁ * s + r₂ * s ^ 2) ∧
        (∃ a₀ a₁ a₂ r₁ r₂ : ℝ, 0 ≤ a₂ ∧ r₂ ≤ 0 ∧
          ∀ s ∈ Set.Ici (t (Fin.last n)),
            Θ s = a₀ + a₁ * s + a₂ * s ^ 2 ∧ R s = r₁ * s + r₂ * s ^ 2) := by sorry

end CarbonPricingTraffic
