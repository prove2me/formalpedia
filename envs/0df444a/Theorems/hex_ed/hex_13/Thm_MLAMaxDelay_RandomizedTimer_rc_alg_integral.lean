-- Prove2me | Theorems.hex_ed.hex_13.Thm_MLAMaxDelay_RandomizedTimer_rc_alg_integral
-- name    : MLAMaxDelay.RandomizedTimer.rc_alg_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:40.95586+00:00
-- url     : https://prove2.me/theorems/ed130747-0865-556d-8334-b05bb4adcff0
-- title:
--   $\int_0^1 e^\theta \mathrm{ALG}_\theta\,d\theta\le e\,D(1,n)$
-- statement:
--   Fix an input $I$ with $n$ arrival epochs and, for $\theta\in\mathbb R$, let
--
--   $$\mathrm{ALG}_\theta=\sum_{B\in P_\theta}\bigl(D(B)+\theta\,C(B)\bigr),$$
--
--   where $P_\theta$ is the $\theta$-greedy partition of the epochs. Then $\theta\mapsto e^\theta\,\mathrm{ALG}_\theta$ is interval integrable on $[0,1]$ and
--
--   $$\int_0^1 e^{\theta}\,\mathrm{ALG}_\theta\,d\theta\le e\,D(1,n).$$
--
--   This is inequality (25), obtained by integrating $\frac{d}{d\theta}(e^\theta Q(\theta))=e^\theta\mathrm{ALG}_\theta$ between breakpoints, using the nonnegative jumps of Lemma 5.1 and the endpoint bounds of Lemma 5.2.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Theorem 5.3, eqs. (22)-(25), pp. 14-15

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

namespace MLAMaxDelay.RandomizedTimer

theorem rc_alg_integral {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    IntervalIntegrable (fun θ : ℝ => Real.exp θ *
      ((greedyPartition T I θ).map (fun b =>
        intervalD T I b.1 b.2 + θ * intervalC T I b.1 b.2)).sum) MeasureTheory.volume 0 1 ∧
    ∫ θ in (0:ℝ)..1, Real.exp θ *
      ((greedyPartition T I θ).map (fun b =>
        intervalD T I b.1 b.2 + θ * intervalC T I b.1 b.2)).sum ≤
      Real.exp 1 * intervalD T I 0 (epochs I).length := by sorry

end MLAMaxDelay.RandomizedTimer
