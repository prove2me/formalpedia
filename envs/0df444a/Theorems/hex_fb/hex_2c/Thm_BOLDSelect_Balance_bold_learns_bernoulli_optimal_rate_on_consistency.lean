-- Prove2me | Theorems.hex_fb.hex_2c.Thm_BOLDSelect_Balance_bold_learns_bernoulli_optimal_rate_on_consistency
-- name    : BOLDSelect.Balance.bold_learns_bernoulli_optimal_rate_on_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:12:38.082895+00:00
-- url     : https://prove2.me/theorems/fb2c7699-89b7-53d1-9552-46662290728d
-- title:
--   Bernoulli BOLD: $\Gamma^n_{x^*,x}/n$ converges to the optimal rate on the consistency event
-- statement:
--   For Bernoulli outputs, almost surely on the consistency event, the empirical rates $\Gamma^n_{x^*,x}$ computed by BOLD grow linearly with slope equal to the optimal large-deviations exponent.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs of distinct means $\mu_x\in(0,1)$ and a unique best alternative $x^*$, observed independently. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) from an arbitrary initial vector $\theta^0$, with sample counts $N^n_x$ and sample means $\theta^n_x$. Let $\Gamma^n_{x^*,x}$ be the empirical rate (11) at $(N^n,\theta^n)$, and for an allocation $\beta$ let
--
--   $$
--   G_x(\beta)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big(\beta_{x^*}I_{x^*}(v;\mu_{x^*})+\beta_xI_x(v;\mu_x)\Big)
--   $$
--
--   be the pairwise rate (4). Almost surely, on the event $\{N^n_x\to\infty\text{ for all }x\}$ there is an allocation $\alpha$ with the following properties:
--
--   1. $\alpha_x>0$ for all $x$ and $\sum_x\alpha_x=1$;
--   2. $\alpha$ is optimal for the static problem (2);
--   3. for every $x\neq x^*$,
--   $$
--   \frac{\Gamma^n_{x^*,x}}{n}\ \longrightarrow\ G_x(\alpha).
--   $$
--
--   Since $\alpha$ satisfies the individual balance condition (6), all limits $G_x(\alpha)$ coincide with the optimal value $\Gamma^*=\max_\beta\min_xG_x(\beta)$. In this sense the quantities that BOLD balances are, asymptotically, the optimal rates of (2).
--
--   **Formalization Note** Rates are `ℝ≥0∞`-valued; the statement uses `toReal`, which is harmless because all quantities involved are finite. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta=\max(0,\min(1,\theta))$; `X · ω` is a BOLD run for every $\omega$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3: pairwise rate (4), problem (2), conditions (5)-(6), pp. 3370-3371; empirical rates (11), p. 3372; Section 4: Theorem 4 and concluding claim, pp. 3374-3375; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_bernoulli_optimal_rate_on_consistency
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
        (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
          (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
          (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
        ∀ x : Fin M, x ≠ xstar →
          Tendsto (fun n => (gammaRate Fam (sampleCount (fun m => X m ω) n)
            (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar x).toReal / n) atTop
            (𝓝 ((⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
              ENNReal.ofReal (α x) * rateE Fam x v (μ x)).toReal)) := by sorry

end BOLDSelect.Balance
