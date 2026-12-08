-- Prove2me | Theorems.hex_e4.hex_b5.Thm_BOLDSelect_Balance_bernoulli_pairwise_exact_rate
-- name    : BOLDSelect.Balance.bernoulli_pairwise_exact_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:32:03.302646+00:00
-- url     : https://prove2.me/theorems/e4b54870-04ee-5481-9268-b5f0edb01d78
-- title:
--   Bernoulli exact pairwise rate: $-\frac1n\log P(\theta^n_x\le\theta^n_y)\to\alpha_1K(u\|p)+\alpha_2K(u\|q)$
-- statement:
--   **Exact pairwise large-deviations rate for Bernoulli systems (equations (3)–(4) for Bernoulli outputs).**
--
--   Consider the sampling model of the paper with Bernoulli outputs: observations $W_{x,k}$ are mutually independent, $W_{x,k}\sim\mathrm{Bernoulli}(p)$ and $W_{y,k}\sim\mathrm{Bernoulli}(q)$ with $0<q\le p<1$. Let $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$ be the sample counts, and let $\theta^n_x$, $\theta^n_y$ be the sample means. Let $u\in(0,1)$ be the point whose log-odds is the $\alpha$-weighted average of the two log-odds,
--   $$(\alpha_1+\alpha_2)\log\frac{u}{1-u}=\alpha_1\log\frac{p}{1-p}+\alpha_2\log\frac{q}{1-q}.$$
--   Write $K(u\,\|\,p)=u\log\frac up+(1-u)\log\frac{1-u}{1-p}$ for the Bernoulli Kullback–Leibler divergence, which is the rate function $I(u;p)$ of a Bernoulli$(p)$ sample mean. Then for every $\eta>0$, for all sufficiently large $n$,
--   $$e^{-n(\Gamma+\eta)}\le P\big(\theta^n_x\le\theta^n_y\big)\le e^{-n(\Gamma-\eta)},\qquad\Gamma=\alpha_1K(u\,\|\,p)+\alpha_2K(u\,\|\,q).$$
--   That is, $-\frac1n\log P(\theta^n_x\le\theta^n_y)\to\Gamma$.
--
--   This is the paper's identity (4) for Bernoulli outputs, one of the distributional examples mentioned on p. 3372. The value $u$ is the unique solution of (9) for Bernoulli rate functions, so $\Gamma$ is the minimum in (4). The probability of wrongly ordering the two systems therefore decays at the rate given by the infimum in (4).
--
--   **Formalization Note.** The Bernoulli$(p)$ law is the measure $(1-p)\delta_0+p\delta_1$. The sampling model is `ObsArray P F W`, and the two-sided bound for every $\eta>0$ is the precise form of the limit.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, eqs. (3)-(4) and (9), instantiated for Bernoulli outputs (p. 3372: examples of other distributional families, Chen and Ryzhov 2019a)

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem bernoulli_pairwise_exact_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (p q : ℝ)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hqp : q ≤ p)
    (hFx : F x = ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal p • Measure.dirac (1 : ℝ))
    (hFy : F y = ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal q • Measure.dirac (1 : ℝ))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (u : ℝ) (hu : 0 < u ∧ u < 1)
    (hroot : (α₁ + α₂) * Real.log (u / (1 - u)) =
      α₁ * Real.log (p / (1 - p)) + α₂ * Real.log (q / (1 - q)))
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / p) +
          (1 - u) * Real.log ((1 - u) / (1 - p))) + α₂ * (u * Real.log (u / q) +
          (1 - u) * Real.log ((1 - u) / (1 - q))) + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / p) +
          (1 - u) * Real.log ((1 - u) / (1 - p))) + α₂ * (u * Real.log (u / q) +
          (1 - u) * Real.log ((1 - u) / (1 - q))) - η)))) := by sorry

end BOLDSelect.Balance
