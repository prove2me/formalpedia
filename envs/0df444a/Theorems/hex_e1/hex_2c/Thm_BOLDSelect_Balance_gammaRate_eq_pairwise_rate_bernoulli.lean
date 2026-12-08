-- Prove2me | Theorems.hex_e1.hex_2c.Thm_BOLDSelect_Balance_gammaRate_eq_pairwise_rate_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_eq_pairwise_rate_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:35:15.784769+00:00
-- url     : https://prove2.me/theorems/e12c2006-49b5-588f-b7d6-f0bae5e3d559
-- title:
--   Bernoulli: the BOLD rate (11) at the true means equals the pairwise exponent (4)
-- statement:
--   For Bernoulli outputs, the BOLD quantity (11) evaluated at the true means equals the pairwise large-deviations exponent (4) with the sample counts as weights.
--
--   Let every alternative have Bernoulli outputs, alternative $z$ having success probability $p_z\in(0,1)$. Let $x^*$ and $x$ be alternatives with $p_x<p_{x^*}$, and let $N$ be sample counts with $N_{x^*}\ge1$ and $N_x\ge1$. Let $u_{x^*,x}$ be the solution of (10) with the sample means replaced by the true means. Then
--   $$\Gamma_{x^*,x}=N_{x^*}I_{x^*}(u_{x^*,x};p_{x^*})+N_xI_x(u_{x^*,x};p_x)=\inf_{u\in[p_x,p_{x^*}]}\ N_{x^*}I_{x^*}(u;p_{x^*})+N_xI_x(u;p_x),$$
--   where $I_z(u;p)=u\log\frac up+(1-u)\log\frac{1-u}{1-p}$ is the Bernoulli rate function (Kullback–Leibler divergence).
--
--   This is the precise sense of the remark after (11) (p. 3372) that "$\Gamma^n_{x^*,x}$ is analogous to $\Gamma_x$": with exact plug-in means, the BOLD rate (11) is the Glynn–Juneja pairwise exponent (4) at allocation $(N_{x^*},N_x)$. Bernoulli outputs are the paper's motivating discrete example (pp. 3372–3373). The platform's general version of this identity assumes a parameter space that Bernoulli laws, supported on $\{0,1\}$, do not satisfy, so the Bernoulli case is stated separately here.
--
--   **Formalization Note** `gammaRate Fam N p x* x` is the platform's (11), computed in $[0,\infty]$ with the chosen root `root Fam N p x* x` of (10). The family is $\theta\mapsto(1-\theta)\delta_0+\theta\delta_1$ with $\theta$ clamped to $[0,1]$. The counts enter (4) as elements of $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2-3, pp. 3370-3372: eq. (4) Gamma_x(alpha_x*, alpha_x; mu), eq. (10)-(11) Gamma^n_(x,y) = N_x I^n_x(u^n_(x,y)) + N_y I^n_y(u^n_(x,y)), and the remark that Gamma^n_(x*,x) is analogous to Gamma_x; Bernoulli family

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
import Theorems.hex_71.hex_04.Thm_BOLDSelect_Balance_bernoulli_pairwise_rate_unique_minimizer

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gammaRate_eq_pairwise_rate_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (N : Fin M → ℕ) (h1 : 0 < N xstar) (h2 : 0 < N w) :
    gammaRate Fam N p xstar w =
      ⨅ v ∈ Icc (p w) (p xstar), (N xstar : ℝ≥0∞) * rateE Fam xstar v (p xstar) +
        (N w : ℝ≥0∞) * rateE Fam w v (p w) := by sorry

end BOLDSelect.Balance
