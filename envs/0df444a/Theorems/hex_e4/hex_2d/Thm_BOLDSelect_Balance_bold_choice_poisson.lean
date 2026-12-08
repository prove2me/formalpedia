-- Prove2me | Theorems.hex_e4.hex_2d.Thm_BOLDSelect_Balance_bold_choice_poisson
-- name    : BOLDSelect.Balance.bold_choice_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:21:16.283231+00:00
-- url     : https://prove2.me/theorems/e42d61b2-422f-5dd9-bcbf-442afd056656
-- title:
--   Poisson: the BOLD rule (12)-(13) in closed form (Poisson analogue of (14)-(15))
-- statement:
--   **The BOLD sampling rule (12)–(13) in closed form for Poisson outputs.**
--
--   Suppose system $x$ produces Poisson outputs, so that the member with mean $\theta>0$ is $\mathrm{Poisson}(\theta)$. Consider a state of the algorithm with sample sizes $N_x\ge1$ and positive sample means $\theta_x$, where the current best $b$ is unique ($\arg\max_x\theta_x=\{b\}$). For every $x$ let
--   $$U_x=\exp\Big(\frac{N_b\log\theta_b+N_x\log\theta_x}{N_b+N_x}\Big)$$
--   be the weighted geometric mean of $\theta_b$ and $\theta_x$, which is the solution $u^n_{b,x}$ of (10). Let $\Lambda^*_\theta(u)=u\log\frac u\theta-u+\theta$ be the Poisson rate function. Then a choice $c$ is allowed by BOLD (Figure 1, p. 3372) if and only if:
--
--   1. if $\displaystyle\sum_{x\ne b}\frac{\Lambda^*_{\theta_b}(U_x)}{\Lambda^*_{\theta_x}(U_x)}>1$, which is condition (12), then $c=b$;
--   2. otherwise $c\ne b$, and $c$ minimizes over $x\ne b$ the quantity (13)
--   $$\Gamma_{b,x}=N_b\theta_b+N_x\theta_x-(N_b+N_x)\,U_x .$$
--
--   This is the Poisson analogue of the explicit normal form (14)–(15) of the BOLD rule on p. 3372, where the paper notes that for other families "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13)". In the Poisson case, (13) compares the gap between a weighted arithmetic mean and a weighted geometric mean of the two sample means.
--
--   **Formalization Note.** BOLD's allowed choices are the predicate `BOLDChoice Fam N θ c`. The family is the pushforward of `poissonMeasure θ` along $\mathbb N\to\mathbb R$ for $\theta>0$, and a point mass otherwise. $U$ is introduced by a `let`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Figure 1 and p. 3372: the BOLD rule (12)-(13) and its explicit normal form (14)-(15); explicit forms for other families (Chen and Ryzhov 2019a), here Poisson outputs

import Theorems.hex_b5.hex_e2.Thm_BOLDSelect_Balance_balanceSum_poisson
import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_choice_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) :
    let U : Fin M → ℝ := fun x => Real.exp (((N b : ℝ) * Real.log (θ b) +
      (N x : ℝ) * Real.log (θ x)) / ((N b : ℝ) + (N x : ℝ)))
    BOLDChoice Fam N θ c ↔
      ((1 < ∑ x ∈ univ.erase b, (U x * Real.log (U x / θ b) - U x + θ b) /
          (U x * Real.log (U x / θ x) - U x + θ x)) → c = b) ∧
      (¬ (1 < ∑ x ∈ univ.erase b, (U x * Real.log (U x / θ b) - U x + θ b) /
          (U x * Real.log (U x / θ x) - U x + θ x)) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (N b : ℝ) * θ b + (N c : ℝ) * θ c - ((N b : ℝ) + (N c : ℝ)) * U c ≤
            (N b : ℝ) * θ b + (N x : ℝ) * θ x - ((N b : ℝ) + (N x : ℝ)) * U x) := by sorry

end BOLDSelect.Balance
