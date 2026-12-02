-- Prove2me | Theorems.hex_f4.hex_be.Thm_GMCPBandit_Regret_margin_regret_integral
-- name    : GMCPBandit.Regret.margin_regret_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:15:16.685078+00:00
-- url     : https://prove2.me/theorems/f4be5af4-3a37-5cc1-a45e-c736b54b0852
-- title:
--   Margin bound (EC.44): $\mathbb E\big[\Delta_j(x)\mathbf 1\{0<\Delta_j(x)\le\gamma\}\big]\le|\mathcal K|CR_{\max}\gamma^2$
-- statement:
--   Let $\mathcal P_x$ be a finite measure on covariates and let $(\nu,g)$ be a GLM reward family. Assume the margin condition A.2 with constant $C>0$:
--   $$\mathcal P_x\Big(0<\big|\mu(x^\top\beta_i)-\mu(x^\top\beta_j)\big|\le\gamma\Big)\le CR_{\max}\gamma\qquad(i\ne j,\ \gamma>0).$$
--   For a decision $j$ let
--   $$\Delta_j(x)=\max_k\mu(x^\top\beta_k)-\mu(x^\top\beta_j)\ \ge0$$
--   be its regret at covariate $x$. Then for every $\gamma\ge0$,
--   $$\int\Delta_j(x)\,\mathbf 1\{0<\Delta_j(x)\le\gamma\}\,d\mathcal P_x(x)\ \le\ |\mathcal K|\,C\,R_{\max}\,\gamma^2.$$
--
--   When the whole-sample estimates predict every expected reward to within $\gamma/2$, a suboptimal decision $j$ can only be played at covariates where its gap $\Delta_j(x)$ is at most $\gamma$; compare `shortlist_argmax_regret`. The lemma shows that the expected regret from such near-ties is quadratic in $\gamma$, which is the step (EC.44) of the proof of Theorem 1. With $\gamma\asymp t^{-1/2}$ it yields an $O(1/t)$ regret per round, and hence logarithmic cumulative regret.
--
--   **Formalization Note** The margin condition is `A2 PX ν g β Rmax C`, and the maximum is `⨆ k`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 8, A.2 (margin condition); pp. ec6–ec7, proof of Theorem 1, (EC.43)–(EC.44)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Margin bound for near-ties** (the step (EC.44) in the proof of Theorem 1). Under the margin
condition A.2 with constant `C`, for every decision `j` and `γ ≥ 0`, the gap
`Δ_j(x) = max_k μ(xᵀβ_k) − μ(xᵀβ_j)` satisfies
`∫ Δ_j(x) 1{0 < Δ_j(x) ≤ γ} d𝒫_x(x) ≤ |𝒦| C R_max γ²`. -/
theorem margin_regret_integral {d K : ℕ} [NeZero K] (PX : Measure (Fin d → ℝ))
    [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax C : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA2 : A2 PX ν g β Rmax C) (j : Fin K) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∫ x, {x | 0 < (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j) ∧
        (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j) ≤ γ}.indicator
        (fun x => (⨆ k, meanFn ν g (x ⬝ᵥ β k)) - meanFn ν g (x ⬝ᵥ β j)) x ∂PX ≤
      K * C * Rmax * γ ^ 2 := by sorry

end GMCPBandit.Regret
