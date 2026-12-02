-- Prove2me | Theorems.hex_f0.hex_a8.Thm_GMCPBandit_Regret_prop4_event_error
-- name    : GMCPBandit.Regret.prop4_event_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:45:04.457479+00:00
-- url     : https://prove2.me/theorems/f0a8d314-354d-524e-92d7-fa9931049344
-- title:
--   Deterministic core of Proposition 4: on the gradient and Hessian events, $\|\hat\beta_{2sWL}-\beta_k\|_1\le20s\lambda/(p^*\kappa)$
-- statement:
--   Assume A.1 (constants $x_{\max},s,R_{\max},\beta_{\min},b$), A.3 (constants $h,p^*$ and the partition $\mathcal K=\mathcal K_o\cup\mathcal K_s$), A.4 (constant $\kappa$) and A.5 (constants $\sigma,\sigma_2,\sigma_3$), with $\mathcal P_x$ a finite measure. Let $k\in\mathcal K_o$, let $U_k$ be its optimality region and $\Sigma_k(\xi)$ the expected Hessian of A.4. Write $f(r\mid\eta)=-\log g(r\mid\eta)$. Let $\hat\beta$ be any 2-step weighted Lasso estimate (2sWL, p. 12) with inputs $a,\lambda>0$ computed from data $(x_j,r_j)_{j=1}^n$, $n\ge1$, with $x_j\in\mathcal X$ and $|r_j|\le R_{\max}$.
--
--   Suppose $15\le\frac{p^*\kappa}{4s}\,a$, and let $\mathcal N\subseteq B_b=\{\|\xi\|_1\le b\}$ be finite and such that every point of $B_b$ is within $\ell_1$-distance $\eta=\frac{p^*\kappa}{64s\sigma_3x_{\max}^3}$ of $\mathcal N$. Assume the two events
--   1. (score) $\Big|\frac1n\sum_jf'(r_j\mid x_j^\top\beta_k)x_{j,i}\Big|\le\frac\lambda4$ for every coordinate $i$;
--   2. (Hessian) for every $\xi'\in\mathcal N$ and all $i,l$,
--   $$\Big|\frac1n\sum_j\mathbf 1\{x_j\in U_k\}f''(r_j\mid x_j^\top\xi')x_{j,i}x_{j,l}-\mathcal P_x(U_k)\,\Sigma_k(\xi')_{il}\Big|\le\frac{p^*\kappa}{64s}.$$
--
--   Then
--   $$\|\hat\beta-\beta_k\|_1\le\frac{20\,s\,\lambda}{p^*\kappa}.$$
--
--   This is the deterministic part of the proof of Proposition 4 (Lemma EC.9). Once the random sample of decision $k$ has the two properties above, which happen with high probability by the concentration of the score (EC.63) and of the sample Hessian (EC.120)–(EC.123), the random-sample MCP estimator is $\ell_1$-accurate at the rate $s\lambda/(p^*\kappa)$.
--
--   **Formalization Note** The estimate is `twoStepEst sel lam a n D` for a weighted-Lasso selection rule satisfying `IsWLSelector`; $f'$ and $f''$ are `deriv` and `iteratedDeriv 2` of `negLogDens`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec18–ec19, Lemma EC.9 (proof of Proposition 4, p. 18): the weighted-Lasso error bound (Lemma EC.7, p. ec12) under the score condition (EC.63) and the restricted eigenvalue of the sample Hessian (A.3–A.5, Lemma EC.4)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Deterministic core of Proposition 4 / Lemma EC.9.** Under A.1, A.3, A.4, A.5, for
`k ∈ 𝒦_o` and data `(x_j, r_j)`, `j < n` (`n ≥ 1`), with covariates in `𝒳` and rewards in
`[−R_max, R_max]`: if the empirical score at `β_k` has sup-norm at most `λ/4`, the restricted
sample Hessian is entrywise within `p*κ/(64 s)` of `𝒫_x(U_k) 𝔼[∇²ℒ(ξ')]` at every point `ξ'` of an
`η`-net `N ⊆ B_b` with `η = p*κ/(64 s σ₃ x_max³)`, and `15 ≤ (p*κ/(4s)) a`, then the 2sWL estimate
with inputs `λ, a` satisfies `‖β̂ − β_k‖₁ ≤ 20 s λ/(p*κ)`. -/
theorem prop4_event_error {d K : ℕ} (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ))
    [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ)
    (xmax s Rmax βmin b h pstar κ σ σ2 σ3 : ℝ) (Ko Ks : Finset (Fin K))
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar)
    (hA4 : A4 𝒳 PX ν g β Ko h s b κ) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (k : Fin K) (hk : k ∈ Ko)
    (n : ℕ) (hn : 1 ≤ n) (D : Fin n → (Fin d → ℝ) × ℝ) (hD𝒳 : ∀ j, (D j).1 ∈ 𝒳)
    (hDr : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax) (lam a : ℝ) (hlam : 0 < lam)
    (hca : 15 ≤ pstar * κ / (4 * s) * a) (N : Finset (Fin d → ℝ)) (hN : ∀ ξ' ∈ N, l1 ξ' ≤ b)
    (hnet : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b →
      ∃ ξ' ∈ N, l1 (ξ - ξ') ≤ pstar * κ / (64 * s * σ3 * xmax ^ 3))
    (hgrad : ∀ i, |(∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ β k) * (D j).1 i) /
      n| ≤ lam / 4)
    (hdev : ∀ ξ' ∈ N, ∀ i l, |(∑ j, (optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (D j).1 *
        iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ ξ') * (D j).1 i * (D j).1 l) /
          n - (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ' i l| ≤
        pstar * κ / (64 * s)) :
    l1 (twoStepEst sel lam a n D - β k) ≤ 20 * s * lam / (pstar * κ) := by sorry

end GMCPBandit.Regret
