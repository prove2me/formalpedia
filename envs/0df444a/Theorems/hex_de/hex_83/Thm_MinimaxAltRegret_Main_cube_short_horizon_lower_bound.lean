-- Prove2me | Theorems.hex_de.hex_83.Thm_MinimaxAltRegret_Main_cube_short_horizon_lower_bound
-- name    : MinimaxAltRegret.Main.cube_short_horizon_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:33.624842+00:00
-- url     : https://prove2.me/theorems/de83706e-58c5-52dc-b1e2-f7219122d434
-- title:
--   Short-horizon alternating-regret lower bound on the cube
-- statement:
--   Let $d,T\ge0$ be integers and let $X=[-1,1]^d\subseteq\mathbb R^d$ be the cube. For every possibly randomized full-information learner on $X$ (actions $x_1,\dots,x_{T+1}$ chosen from past losses and a private seed $\omega\sim\mu$) there is a fixed (oblivious) sequence of continuous convex losses $f_1,\dots,f_T:X\to[0,1]$ such that the alternating regret $R_T=\sup_{u\in X}\sum_{t=1}^T\bigl(f_t(x_t)+f_t(x_{t+1})-2f_t(u)\bigr)$ is integrable and
--
--   $$\mathbb E[R_T]\;\ge\;\frac{\min\{T,d\}}{2}.$$
--
--   This is the short-horizon regime ($T<5\lfloor d/2\rfloor$) of the proof of Theorem 4.1, where the losses are the coordinate losses $f_t(x)=\tfrac{1+\sigma_t x^{(t)}}2$ for $t\le\min\{T,d\}$ and $f_t\equiv0$ afterwards, and the comparator $u^\star_i=-\sigma_i$ has zero loss.
--
--   **Formalization Note** The cube is written as `{x | ∀ i, |x i| ≤ 1}`, exactly the short-horizon branch of `hardDomain`; the actions are the zero-based responses of a `HistoryLearner`.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed pp. 21-22 (PDF pp. 22-23), proof of Theorem 4.1, short-horizon regime

import Mathlib
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem cube_short_horizon_lower_bound :
  ∀ (d T : ℕ), ∀ X : Set (Point d), X = {x | ∀ i, |x i| ≤ 1} →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (learner : HistoryLearner X (Point d → ℝ) Ω),
      ∃ f : ℕ → Point d → ℝ, continuousLosses01 X T f ∧
        Integrable (fun ω => alternatingRegret X T f
          (fun t => (response learner f t ω).val)) μ ∧
        (min (T : ℝ) (d : ℝ)) / 2 ≤
          ∫ ω, alternatingRegret X T f (fun t => (response learner f t ω).val) ∂μ := by sorry
end MinimaxAltRegret.Main
