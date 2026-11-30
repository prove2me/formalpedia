-- Prove2me | Theorems.hex_e2.hex_fe.Thm_FoundationsRL_LSVI_step_optimism
-- name    : FoundationsRL.LSVI.step_optimism
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:37.246448+00:00
-- url     : https://prove2.me/theorems/e2fec3e3-c9eb-4881-b5d4-5e9889c5008b
-- title:
--   Lemma 28, one layer: (7.13) and (7.14) from the in-sample error
-- statement:
--   One layer of Lemma 28: pointwise error and optimism from the in-sample regression error.
--
--   Let $M$ be a low-rank MDP, $R\ge0$, $h\in[H]$, and fix an episode $t$. Assume $\|\hat\theta^t_h\|\le2\sqrt d$, optimism at the next layer, $Q^{M,\star}_{h+1}\le\bar Q^t_{h+1}$, and the in-sample bound
--   $$\sum_{i<t}\big(\langle\phi(s^i_h,a^i_h),\hat\theta^t_h\rangle-[\mathcal T^M_h\bar Q^t_{h+1}](s^i_h,a^i_h)\big)^2\le B.$$
--   Then for all $(x,b)$,
--   $$\big|\langle\phi(x,b),\hat\theta^t_h\rangle-[\mathcal T^M_h\bar Q^t_{h+1}](x,b)\big|\le\sqrt{B+16d}\;\|\phi(x,b)\|_{(\Sigma^t_h)^{-1}},$$
--   and if moreover $B+16d\le R$ then $Q^{M,\star}_h\le\bar Q^t_h$ everywhere.
--
--   This is the inductive step of the proof of Lemma 28 (pp. 136–137), (7.15)–(7.19).
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem step_optimism {S A : Type*} [Countable S] {d H : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (R B : ℝ) (hR : 0 ≤ R)
    (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t h : ℕ) (hh : h ∈ Finset.Icc 1 H)
    (hθ : ‖θhat t h‖ ≤ 2 * Real.sqrt d)
    (hopt : ∀ x b, M.Qstar H (h + 1) x b ≤ Qbar ϕ R H s a θhat t (h + 1) x b)
    (hreg : ∑ i ∈ Finset.Ico 1 t, (inner ℝ (ϕ (s i h) (a i h)) (θhat t h) -
        M.bellman h (Qbar ϕ R H s a θhat t (h + 1)) (s i h) (a i h)) ^ 2 ≤ B) :
    (∀ x b, |inner ℝ (ϕ x b) (θhat t h) - M.bellman h (Qbar ϕ R H s a θhat t (h + 1)) x b| ≤
        Real.sqrt (B + 16 * d) * ellNorm (gram ϕ s a t h) (ϕ x b)) ∧
    (B + 16 * d ≤ R → ∀ x b, M.Qstar H h x b ≤ Qbar ϕ R H s a θhat t h x b) := by
  sorry

end FoundationsRL.LSVI
