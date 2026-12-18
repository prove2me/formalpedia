-- Prove2me | Theorems.hex_e8.hex_6e.Thm_SmallBufferQueues_good_period_potential_decrease
-- name    : SmallBufferQueues.good_period_potential_decrease
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:00:54.62363+00:00
-- url     : https://prove2.me/theorems/e86e538e-9a2e-5574-ae97-8d3a68a60ed7
-- title:
--   The truncated potential decreases in every good period above threshold
-- statement:
--   Under the strict capacity and individual arrival-rate inequalities there are $\delta,\rho>0$ such that, for all sufficiently large $T$, one can choose integer cutoffs $b_i$ and a threshold $\beta>0$. For the potential $X(t)=\sum_i(N_i(t)-b_i)_+$, every good period starting with $X(s)\ge\beta$ satisfies
--   $$
--   X(s+T)-X(s)\le-\rho T.
--   $$
--   This isolates the pathwise decrease in the proof of Theorem 1.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, p. 7, proof of Theorem 1, two good-period cases and choice of tolerance.

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod
import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP
open SmallBufferQueues Classical MeasureTheory Filter

theorem SmallBufferQueues.good_period_potential_decrease {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (hcap : ∑ i, S.lam i < (1/3)*∑ j, S.mu j) (hlam : ∀ i, S.lam i < 1/2) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ᶠ T : ℕ in atTop, ∃ (b : Fin n → ℕ) (β : ℝ), 0 < β ∧
      ∀ (s : ℕ) (ω : ℕ → Noise n m),
        let X := fun t => ((∑ i, ((traj S π x ω t).queue i - b i) : ℕ) : ℝ)
        goodPeriod S π x s T δ ω → β ≤ X s → X (s+T) - X s ≤ -(ρ*T) := by sorry
