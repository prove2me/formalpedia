-- Prove2me | Theorems.hex_e6.hex_65.Thm_Sublemma_MO_mo_345785
-- name    : Sublemma.MO.mo_345785
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:17.384158+00:00
-- url     : https://prove2.me/theorems/e665d635-1cc7-5b88-8b61-d0b63f64d6c9
-- title:
--   A ball inside the intersection of two equal balls
-- statement:
--   In a real normed space, let $d=\operatorname{dist}(a,b)\le2R$. The midpoint $m$ belongs to both closed balls of radius $R$ about $a$ and $b$, and their intersection contains the closed ball of radius $R-d/2$ about $m$.
-- source:
--   https://mathoverflow.net/questions/345785

import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_345785 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ a b : E, ∀ R : ℝ,
    dist a b ≤ 2 * R →
    midpoint ℝ a b ∈ Metric.closedBall a R ∩ Metric.closedBall b R ∧
    Metric.closedBall (midpoint ℝ a b) (R - dist a b / 2) ⊆
      Metric.closedBall a R ∩ Metric.closedBall b R := by sorry
end Sublemma.MO
