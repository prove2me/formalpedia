-- Prove2me | Theorems.hex_db.hex_bf.Thm_BOLDSelect_Balance_bold_choice_gamma
-- name    : BOLDSelect.Balance.bold_choice_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:16:35.554409+00:00
-- url     : https://prove2.me/theorems/dbbf9ddb-1bfa-503e-bf03-1153d36b12a7
-- title:
--   Gamma: the BOLD rule (12)-(13) in closed form (gamma analogue of (14)-(15))
-- statement:
--   **The BOLD sampling rule (12)–(13) in closed form for gamma outputs.**
--
--   Suppose system $x$ produces gamma distributed outputs with known shape $k_x>0$, so that the member with mean $\theta$ is $\mathrm{Gamma}(k_x,\text{rate }k_x/\theta)$. Consider a state of the algorithm with sample sizes $N_x\ge1$ and positive sample means $\theta_x$, where the current best $b$ is unique ($\arg\max_x\theta_x=\{b\}$). For every $x$ let
--   $$U_x=\frac{N_bk_b+N_xk_x}{N_bk_b/\theta_b+N_xk_x/\theta_x}$$
--   be the weighted harmonic mean of $\theta_b$ and $\theta_x$, which is the solution $u^n_{b,x}$ of (10). Let $\varphi(s)=s-1-\log s$. Then a choice $c$ is allowed by BOLD (Figure 1, p. 3372) if and only if:
--
--   1. if $\displaystyle\sum_{x\ne b}\frac{k_b\,\varphi(U_x/\theta_b)}{k_x\,\varphi(U_x/\theta_x)}>1$, which is condition (12), then $c=b$;
--   2. otherwise $c\ne b$, and $c$ minimizes over $x\ne b$ the quantity (13)
--   $$\Gamma_{b,x}=N_bk_b\log\frac{\theta_b}{U_x}+N_xk_x\log\frac{\theta_x}{U_x}.$$
--
--   On p. 3372 the paper writes the BOLD rule explicitly for normal outputs as (14)–(15). It notes that for other families "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13)", and that Chen and Ryzhov (2019a) do this for three further families. This theorem is that explicit form for gamma outputs, which include exponential outputs ($k_x=1$).
--
--   **Formalization Note.** BOLD's allowed choices are the predicate `BOLDChoice Fam N θ c`, with the family $\theta\mapsto\mathrm{Gamma}(k_x,k_x/\theta)$ for $\theta>0$ and a point mass otherwise. $U$ is introduced by a `let`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Figure 1 and p. 3372: the BOLD rule (12)-(13) and its explicit normal form (14)-(15); explicit forms for other families (Chen and Ryzhov 2019a), here gamma outputs

import Theorems.hex_21.hex_80.Thm_BOLDSelect_Balance_balanceSum_gamma
import Theorems.hex_e6.hex_89.Thm_BOLDSelect_Balance_gammaRate_gamma

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_choice_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) :
    let U : Fin M → ℝ := fun x => ((N b : ℝ) * k b + (N x : ℝ) * k x) /
      ((N b : ℝ) * k b / θ b + (N x : ℝ) * k x / θ x)
    BOLDChoice Fam N θ c ↔
      ((1 < ∑ x ∈ univ.erase b, k b * (U x / θ b - 1 - Real.log (U x / θ b)) /
          (k x * (U x / θ x - 1 - Real.log (U x / θ x)))) → c = b) ∧
      (¬ (1 < ∑ x ∈ univ.erase b, k b * (U x / θ b - 1 - Real.log (U x / θ b)) /
          (k x * (U x / θ x - 1 - Real.log (U x / θ x)))) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (N b : ℝ) * k b * Real.log (θ b / U c) + (N c : ℝ) * k c * Real.log (θ c / U c) ≤
            (N b : ℝ) * k b * Real.log (θ b / U x) + (N x : ℝ) * k x * Real.log (θ x / U x)) := by sorry

end BOLDSelect.Balance
