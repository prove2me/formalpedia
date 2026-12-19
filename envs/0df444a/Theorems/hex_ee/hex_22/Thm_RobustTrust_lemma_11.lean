-- Prove2me | Theorems.hex_ee.hex_22.Thm_RobustTrust_lemma_11
-- name    : RobustTrust.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:01.191376+00:00
-- url     : https://prove2.me/theorems/ee22fc23-9c57-5c03-90cb-1c0d361a2b19
-- title:
--   Lemma 11 (Spherical U) — the Bregman distance is increasing in −n·μ and unimodal in r with minimum at max{0, n·μ}
-- statement:
--   Let $\tilde U$ be $C^2$ and even with $\tilde U''>0$ on $[0,r_0]$, $U(\mu)=\tilde U(\|\mu\|)$, $n$ a unit vector, $\mu'(r,n)=rn$. For $\mu$ in the ball $C=\{\|\mu\|\le r_0\}$: (i) for $0<r\le r_0$, $D_U(\mu,rn)$ is strictly increasing in $-n\cdot\mu$ among points of the same norm; (ii) $r\mapsto D_U(\mu,rn)$ is strictly decreasing on $[0,\max\{0,n\cdot\mu\}]$ and strictly increasing on $[\max\{0,n\cdot\mu\},r_0]$.
--
--   Differences from the source:
--   - generalization: the hyperplane parallel to the belief simplex with the Euclidean norm → any finite-dimensional real inner product space E; reason: the hyperplane is such a space
--   - generalization: Ũ'' > 0 → Ũ'' > 0 on [0, r₀]; reason: only radii in [0, r₀] occur
--   - encoding: U(μ) = Ũ(‖μ‖) twice continuously differentiable → Ũ : ℝ → ℝ even and C²; reason: only Ũ on [0, ∞) enters U; evenness encodes Ũ'(0) = 0, forced by differentiability of U at 0
--   - reading: (i) 'strictly increasing in −n · μ' → for μ, μ' ∈ C with ‖μ'‖ = ‖μ‖, −n·μ < −n·μ' implies D_U(μ, rn) < D_U(μ', rn); reason: D_U(μ, rn) depends on μ only through ‖μ‖ and n · μ; ‖μ‖ held fixed
--   - reading: (ii) 'unimodal in r with a minimum at r = max{0, n · μ}' → strictly decreasing on [0, max{0, n·μ}] and strictly increasing on [max{0, n·μ}, r₀]; reason: unimodality with the stated minimizer
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 11, p. 75 (PDF 76)

import Mathlib
import Definitions.hex_c0.hex_49.Def_RobustTrust_Extensions
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 11 (Spherical U) (arXiv:2602.09490v3, Lemma 11, p. 75 (PDF 76)). Let
`U(μ) = Ũ(‖μ‖)` with `Ũ` twice continuously differentiable, `Ũ'' > 0`, and `μ'(r, n) = r n` for a
unit direction `n` and `r ∈ [0, r₀]`. Then for any `μ ∈ C = {‖μ‖ ≤ r₀}`: (i) `D_U(μ, μ'(r, n))` is
strictly increasing in `−n · μ` whenever `r > 0`; (ii) `D_U(μ, μ'(r, n))` is a unimodal function
of `r ∈ [0, r₀]` with its minimum at `r = max{0, n · μ}`.

**Formalization Note.** Stated on any finite-dimensional real inner product space `E` (the
hyperplane parallel to the simplex is one). (i) compares two points `μ, μ' ∈ C` of equal norm
(`D_U(μ, rn)` depends on `μ` only through `‖μ‖` and `n · μ`). (ii) is strict decrease on
`[0, max{0, n · μ}]` and strict increase on `[max{0, n · μ}, r₀]`. `Ũ` is even (only its values on
`[0, ∞)` enter `U`) and `Ũ'' > 0` is required on `[0, r₀]`. -/
theorem lemma_11 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] (Ut : ℝ → ℝ) (hC2 : ContDiff ℝ 2 Ut) (heven : ∀ r, Ut (-r) = Ut r)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hpos : ∀ r ∈ Icc (0 : ℝ) r₀, 0 < deriv (deriv Ut) r)
    (n : E) (hn : ‖n‖ = 1) :
    (∀ r ∈ Ioc (0 : ℝ) r₀, ∀ μ μ' : E, ‖μ‖ ≤ r₀ → ‖μ'‖ = ‖μ‖ →
        -inner ℝ n μ < -inner ℝ n μ' → radialBregman Ut μ (r • n) < radialBregman Ut μ' (r • n)) ∧
      ∀ μ : E, ‖μ‖ ≤ r₀ →
        StrictAntiOn (fun r => radialBregman Ut μ (r • n)) (Icc 0 (max 0 (inner ℝ n μ))) ∧
          StrictMonoOn (fun r => radialBregman Ut μ (r • n)) (Icc (max 0 (inner ℝ n μ)) r₀) := by sorry

end RobustTrust
