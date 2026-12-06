-- Prove2me | Theorems.hex_f4.hex_e5.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstWeakAbove_admissibleStop
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstWeakAbove_admissibleStop
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T17:21:52.99699+00:00
-- url     : https://prove2.me/theorems/f4e53290-81e7-51e3-ae01-88587854b430
-- title:
--   Result 9.10, ladder repair K1 chain STOP: the first weak upcrossing time is admissible for the source filtration
-- statement:
--   Node STOP of the ladder chain behind node K1 of the ladder repair of Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full model context, for every level $a \in \mathbb{R}$, the first weak upcrossing time $\tau_a = \inf\{s \ge 0 : X_s \ge a\}$ (with $\tau_a = \infty$ when the level is never reached, and an immediate hit at time $0$ allowed) is an admissible stopping time for the source filtration $\mathcal{F}$: for every $t \ge 0$, the event $\{\tau_a \le t\}$ belongs to $\mathcal{F}_t$. This is the debut theorem for the half-line $[a, \infty)$ in the corpus's own admissibility form. Two features of the context do the work: almost every path of $X$ is cadlag, so the infimum of the hitting set, when finite, is attained (a decreasing sequence of hits converges to the infimum and right-continuity closes the set there); and the filtration is the completed natural filtration, right-continuous by the source model, which is what the debut argument consumes. No elementary countable identity proves this node: the cadlag path that rises linearly to $a$ on $[0, a)$, jumps down at $a$ and decreases afterwards has running supremum $a$ on $[0, t]$ unattained and $\tau_a > t$, which defeats the naive identities $\{\tau_a \le t\} = \{\bar X_t \ge a\}$ and their approximate-hit variants. The node is the measurability input for the strong Markov step in node FP of the chain.
-- source:
--   Kyprianou (2006), Chapters 2, 3 and 9; node STOP of the K1 ladder chain in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-06.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstWeakAbove_admissibleStop :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    ∀ a : ℝ, B1.AdmissibleStop F (B1.firstWeakAbove X a) := by
  sorry

end Kyprianou.Ch09
