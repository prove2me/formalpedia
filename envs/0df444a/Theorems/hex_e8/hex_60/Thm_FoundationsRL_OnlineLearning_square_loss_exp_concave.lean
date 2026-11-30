-- Prove2me | Theorems.hex_e8.hex_60.Thm_FoundationsRL_OnlineLearning_square_loss_exp_concave
-- name    : FoundationsRL.OnlineLearning.square_loss_exp_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:45:26.995084+00:00
-- url     : https://prove2.me/theorems/e8602909-6544-593d-b8b2-dff449972130
-- title:
--   Square loss is exp-concave with $\eta=\tfrac12$ on $[0,1]$
-- statement:
--   Let $y\in[0,1]$ and let $\ell(a,y)=(a-y)^2$ be the square loss. Then the function
--   $$
--   a\;\longmapsto\;\exp\Big\{-\tfrac12\,(a-y)^2\Big\}
--   $$
--   is concave on $[0,1]$. In other words, the square loss is **exp-concave with parameter $\eta=\tfrac12$** on predictions and outcomes in $[0,1]$.
--
--   Exp-concavity is what makes the *averaged* variant of Exponential Weights work for the square loss: by Jensen's inequality, for any distribution $q$ on a finite class $\mathcal F$ of $[0,1]$-valued predictors,
--   $$
--   \sum_{f\in\mathcal F} q(f)\,e^{-\frac12 (f(x)-y)^2}\le e^{-\frac12(\bar f(x)-y)^2},\qquad \bar f=\mathbb E_{f\sim q}[f],
--   $$
--   so the loss of the averaged prediction is bounded by the one-round change of the Exponential Weights potential at $\eta=\tfrac12$. This yields the bound $\mathbf{Reg}\le 2\log|\mathcal F|$ in Proposition 3 (square-loss clause), where the notes (Remark 6) argue through mixability at $\eta=2$ instead, whose prediction is not the average.
--
--   **Formalization Note.** The range $[0,1]$ matters: the second derivative of $a\mapsto e^{-(a-y)^2/2}$ is $((a-y)^2-1)e^{-(a-y)^2/2}$, which is nonpositive exactly when $|a-y|\le1$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, https://arxiv.org/abs/2312.16730, Proposition 3 (p. 16, square-loss case) and Remark 6 (pp. 18-19); exp-concavity of square loss as in Cesa-Bianchi & Lugosi, Prediction, Learning, and Games (2006), Section 3.3.

import Mathlib
import Definitions.hex_dd.hex_a2.Def_FoundationsRL_OnlineLearning_Losses
namespace FoundationsRL.OnlineLearning

/-- **Exp-concavity of the square loss at `η = 1/2` on `[0, 1]`.** Supporting lemma for the square-loss clause of
Proposition 3, Foster & Rakhlin, arXiv:2312.16730v1, p. 16 (cf. Remark 6, pp. 18–19): for `y ∈ [0, 1]`,
`a ↦ exp(-(1/2) (a - y)²)` is concave on `[0, 1]`. -/
theorem square_loss_exp_concave (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun a => Real.exp (-(1 / 2) * squareLoss a y)) := by sorry

end FoundationsRL.OnlineLearning
