-- Prove2me | Theorems.hex_dc.hex_aa.Thm_BOLDSelect_Balance_bernoulli_optimal_allocation_fastest_pics
-- name    : BOLDSelect.Balance.bernoulli_optimal_allocation_fastest_pics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:30:41.291576+00:00
-- url     : https://prove2.me/theorems/dcaab201-389b-5261-bdfc-7cc30e48630c
-- title:
--   Bernoulli: the allocation solving (5)-(6) gives the fastest PICS decay among allocations $N/n\to\beta$
-- statement:
--   **For Bernoulli outputs, the allocation satisfying the optimality conditions (5)–(6) gives the fastest exponential decay of the probability of incorrect selection.**
--
--   Consider $M$ Bernoulli systems. The observations $W_{x,k}\sim\mathrm{Bernoulli}(p_x)$ are mutually independent, $0<p_x<1$, and system $x^*$ is the unique best: $p_x<p_{x^*}$ for all $x\ne x^*$. Write $\operatorname{logit}t=\log\frac t{1-t}$ and $K(u\|p)=u\log\frac up+(1-u)\log\frac{1-u}{1-p}$ for the Bernoulli Kullback–Leibler divergence, which is the Cramér rate function of the Bernoulli$(p)$ law. For an allocation $\gamma$ with positive entries, let $U_x(\gamma)\in(0,1)$ be defined by
--   $$\operatorname{logit}U_x(\gamma)=\frac{\gamma_{x^*}\operatorname{logit}p_{x^*}+\gamma_x\operatorname{logit}p_x}{\gamma_{x^*}+\gamma_x},$$
--   and set
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}K(U_x(\gamma)\|p_{x^*})+\gamma_xK(U_x(\gamma)\|p_x)\Big].$$
--   $E(\gamma)$ is the objective $\Gamma(\gamma;\mu)=\min_x\Gamma_x$ of problem (2) for Bernoulli outputs. Each $\Gamma_x$ is given by (4), and its minimizing $u$ is $U_x(\gamma)$.
--
--   Let $q$ be a probability vector with positive entries that satisfies the optimality conditions of the paper in Bernoulli form, with $U_x=U_x(q)$:
--
--   1. the total balance condition (5): $\displaystyle\sum_{x\ne x^*}\frac{K(U_x\|p_{x^*})}{K(U_x\|p_x)}=1$;
--   2. the individual balance condition (6): the pairwise rates $q_{x^*}K(U_x\|p_{x^*})+q_xK(U_x\|p_x)$, $x\ne x^*$, are all equal.
--
--   Let $\beta$ be any other probability vector with positive entries, and let the sample counts satisfy $N^n_x/n\to q_x$ and $N'^n_x/n\to\beta_x$. Let $\mathrm{IS}_n$ and $\mathrm{IS}'_n$ be the events of incorrect selection under the two allocations. Then
--   $$-\frac1n\log P(\mathrm{IS}_n)\to E(q),\qquad -\frac1n\log P(\mathrm{IS}'_n)\to E(\beta),\qquad E(\beta)\le E(q).$$
--
--   This is the statement on pp. 3369–3370 that the solution $\alpha^*$ of (2), characterized by (5)–(6), is the static allocation under which the probability of incorrect selection in (1) decays fastest. Here it is proved for Bernoulli outputs, one of the families on p. 3372.
--
--   **Formalization Note.** The Bernoulli$(p)$ law is $(1-p)\delta_0+p\delta_1$. The map $U$ is passed with its explicit logistic formula $U_x(\gamma)=(1+e^{-L})^{-1}$, where $L$ is the weighted logit average above. $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3370: eq. (1), the convex program (2) whose solution alpha* is the optimal static allocation, Gamma(alpha; mu) = min_x Gamma_x with (4), and the optimality conditions (5)-(6); instantiated for Bernoulli outputs (p. 3372)

import Theorems.hex_18.hex_df.Thm_BOLDSelect_Balance_bernoulli_pics_rate
import Theorems.hex_ff.hex_73.Thm_BOLDSelect_Balance_balance_conditions_optimal
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem bernoulli_optimal_allocation_fastest_pics {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (hF : ∀ x, F x = ENNReal.ofReal (1 - p x) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (p x) • Measure.dirac (1 : ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → p x < p xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ x * Real.log (p x / (1 - p x))) / (γ xstar + γ x))))⁻¹)
    (q : Fin M → ℝ) (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1)
    (h5 : ∑ x ∈ Finset.univ.erase xstar,
      (U q x * Real.log (U q x / p xstar) + (1 - U q x) * Real.log ((1 - U q x) / (1 - p xstar))) /
        (U q x * Real.log (U q x / p x) + (1 - U q x) * Real.log ((1 - U q x) / (1 - p x))) = 1)
    (h6 : ∀ y z, y ≠ xstar → z ≠ xstar →
      q xstar * (U q y * Real.log (U q y / p xstar) +
          (1 - U q y) * Real.log ((1 - U q y) / (1 - p xstar))) +
        q y * (U q y * Real.log (U q y / p y) + (1 - U q y) * Real.log ((1 - U q y) / (1 - p y))) =
      q xstar * (U q z * Real.log (U q z / p xstar) +
          (1 - U q z) * Real.log ((1 - U q z) / (1 - p xstar))) +
        q z * (U q z * Real.log (U q z / p z) + (1 - U q z) * Real.log ((1 - U q z) / (1 - p z))))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (N N' : Fin M → ℕ → ℕ)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x)))
    (hN' : ∀ x, Tendsto (fun n : ℕ => (N' x n : ℝ) / n) atTop (𝓝 (β x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / p xstar) +
          (1 - U γ x) * Real.log ((1 - U γ x) / (1 - p xstar))) +
        γ x * (U γ x * Real.log (U γ x / p x) + (1 - U γ x) * Real.log ((1 - U γ x) / (1 - p x))))
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q)) ∧
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N' xstar n), W xstar j ω) / N' xstar n ≤
          (∑ j ∈ Finset.range (N' x n), W x j ω) / N' x n}) / n) atTop (𝓝 (E β)) ∧
    E β ≤ E q := by sorry

end BOLDSelect.Balance
