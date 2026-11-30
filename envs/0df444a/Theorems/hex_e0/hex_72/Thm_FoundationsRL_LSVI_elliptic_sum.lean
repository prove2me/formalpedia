-- Prove2me | Theorems.hex_e0.hex_72.Thm_FoundationsRL_LSVI_elliptic_sum
-- name    : FoundationsRL.LSVI.elliptic_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:29.205427+00:00
-- url     : https://prove2.me/theorems/e0725da0-c2c8-49cf-ae96-27da10d86790
-- title:
--   Elliptic potential: $\sum_t\min\{1,b\|\phi_t\|_{\Sigma_t^{-1}}\}\le(1+b)\sqrt{2dT\log(1+T/d)}$
-- statement:
--   Summed elliptic bonuses.
--
--   Let $d\ge1$, $\|\phi\|\le1$, fix a layer $h$, actions $a^t_h$ and states $s^t_h$, and let $\Sigma^t_h=\sum_{i<t}\phi(s^i_h,a^i_h)\phi(s^i_h,a^i_h)^\top+I$. For every $b\ge0$,
--   $$\sum_{t=1}^T\min\big\{1,\;b\,\|\phi(s^t_h,a^t_h)\|_{(\Sigma^t_h)^{-1}}\big\}\le(1+b)\sqrt{2dT\log(1+T/d)}.$$
--
--   This combines the elliptic potential lemma (Lemma 11, (3.28)) with Cauchy–Schwarz, as on p. 137.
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

theorem elliptic_sum {S A : Type*} {d : ℕ} (hd : 1 ≤ d) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hϕ : ∀ x b, ‖ϕ x b‖ ≤ 1) (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (h T : ℕ) (b : ℝ)
    (hb : 0 ≤ b) :
    ∑ t ∈ Finset.Icc 1 T, min 1 (b * ellNorm (gram ϕ s a t h) (ϕ (s t h) (a t h))) ≤
      (1 + b) * Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d)) := by
  sorry

end FoundationsRL.LSVI
