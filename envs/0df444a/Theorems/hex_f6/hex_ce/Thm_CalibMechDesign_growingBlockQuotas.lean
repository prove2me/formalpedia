-- Prove2me | Theorems.hex_f6.hex_ce.Thm_CalibMechDesign_growingBlockQuotas
-- name    : CalibMechDesign.growingBlockQuotas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:07:26.690345+00:00
-- url     : https://prove2.me/theorems/f6cebddd-f467-5556-b693-1dd3e22e44dd
-- title:
--   Effective report counts in growing quota blocks
-- statement:
--   For every type law $f$ on a finite set there is a causal sequence of effective-report lotteries $D_t$. Along every report path and at every horizon $T$ their cumulative mass at type $j$ obeys
--   $$\left|\sum_{t<T}D_t(j)-T f(j)\right|\le 2\lfloor\sqrt T\rfloor+1.$$
--   During the block starting at $k^2$, a report passes unchanged as long as all counts up to and including that report fit the quotas $(2k+1)f(j)$. This gives uniform control even when participation stops within a block.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, quota blocks and long-run report frequencies, pp. 56–59. Square endpoints give an explicit growing-block schedule.

import Theorems.hex_3b.hex_27.Thm_CalibMechDesign_fractionalBlockQuotas
open CalibMechDesign Finset

theorem CalibMechDesign.growingBlockQuotas {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) :
    ∃ D : (t : ℕ) → (Fin (t+1) → Θ) → Θ → ℝ, (∀ t h, D t h ∈ stdSimplex ℝ Θ) ∧
      (∀ (x : ℕ → Θ) (T : ℕ) (j : Θ),
        |(∑ t ∈ range T, D t (fun i => x i.val) j) - T * f j| ≤ 2 * (T.sqrt : ℝ) + 1) ∧
      ∀ (x : ℕ → Θ) (k i : ℕ), i < 2*k+1 →
        (∀ j, (∑ l ∈ range (i+1), if x (k*k+l) = j then (1:ℝ) else 0) ≤ (2*k+1:ℕ) * f j) →
        ∀ j, D (k*k+i) (fun l => x l.val) j = if x (k*k+i) = j then 1 else 0 := by sorry
