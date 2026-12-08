-- Prove2me | Theorems.hex_f7.hex_8d.Thm_BOLDSelect_Balance_poisson_pairwise_exact_rate
-- name    : BOLDSelect.Balance.poisson_pairwise_exact_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:37:56.223751+00:00
-- url     : https://prove2.me/theorems/f78d0327-d823-5d5d-bedd-e4b9484bbe52
-- title:
--   Poisson exact pairwise rate: $-\frac1n\log P(\theta^n_x\le\theta^n_y)\to\sum_i\alpha_i(u\log\frac u{\lambda_i}-u+\lambda_i)$
-- statement:
--   **Exact pairwise large-deviations rate for Poisson systems (equations (3)–(4) for Poisson outputs).**
--
--   Consider the sampling model of the paper with Poisson outputs: observations $W_{x,k}$ are mutually independent, $W_{x,k}\sim\mathrm{Poisson}(\lambda_1)$ and $W_{y,k}\sim\mathrm{Poisson}(\lambda_2)$ with $0<\lambda_2\le\lambda_1$. Let $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$ be the sample counts, and let $u>0$ be the $\alpha$-weighted geometric mean of the two intensities,
--   $$(\alpha_1+\alpha_2)\log u=\alpha_1\log\lambda_1+\alpha_2\log\lambda_2 .$$
--   The rate function of a Poisson$(\lambda)$ sample mean is $I(u;\lambda)=u\log\frac u\lambda-u+\lambda$. Then for every $\eta>0$, for all sufficiently large $n$,
--   $$e^{-n(\Gamma+\eta)}\le P\big(\theta^n_x\le\theta^n_y\big)\le e^{-n(\Gamma-\eta)},\qquad\Gamma=\alpha_1I(u;\lambda_1)+\alpha_2I(u;\lambda_2).$$
--   That is, $-\frac1n\log P(\theta^n_x\le\theta^n_y)\to\Gamma$.
--
--   This is the paper's identity (4) for Poisson outputs, one of the distributional examples mentioned on p. 3372. The weighted geometric mean $u$ is the unique solution of (9) for Poisson rate functions, so $\Gamma$ is the minimum in (4).
--
--   **Formalization Note.** The Poisson$(\lambda)$ law on $\mathbb R$ is Mathlib's `poissonMeasure λ.toNNReal` pushed forward along `Nat.cast`. The sampling model is `ObsArray P F W`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, eqs. (3)-(4) and (9), instantiated for Poisson outputs (p. 3372: examples of other distributional families, Chen and Ryzhov 2019a)

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem poisson_pairwise_exact_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (lam₁ lam₂ : ℝ)
    (hlam₂ : 0 < lam₂) (hlam : lam₂ ≤ lam₁)
    (hFx : F x = (poissonMeasure lam₁.toNNReal).map (Nat.cast : ℕ → ℝ))
    (hFy : F y = (poissonMeasure lam₂.toNNReal).map (Nat.cast : ℕ → ℝ))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (u : ℝ) (hu : 0 < u)
    (hroot : (α₁ + α₂) * Real.log u = α₁ * Real.log lam₁ + α₂ * Real.log lam₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / lam₁) - u + lam₁) +
          α₂ * (u * Real.log (u / lam₂) - u + lam₂) + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / lam₁) - u + lam₁) +
          α₂ * (u * Real.log (u / lam₂) - u + lam₂) - η)))) := by sorry

end BOLDSelect.Balance
