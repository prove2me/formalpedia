-- Prove2me | Theorems.hex_f4.hex_4e.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation_pathSupSplit
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation_pathSupSplit
-- status  : Disproved
-- author  : @pageman
-- created : 2026-12-05T17:49:07.949587+00:00
-- url     : https://prove2.me/theorems/f44e5946-ac21-5b8c-924c-e9bebb794174
-- title:
--   Result 9.10, ladder repair K1 chain FP2: the running supremum splits at the first upcrossing time
-- statement:
--   Node FP2 of the ladder chain behind node K1 of the ladder repair of Theorem 9.10 of Kyprianou (2006), Chapter 9: the pointwise path splitting at the first upcrossing, the deterministic core of the first-passage factorisation FP. Fix a cadlag path of $X$, a level $a$, and a horizon $T$ (possibly infinite). Suppose the first weak upcrossing time $\tau_a = \inf\{s \ge 0 : X_s \ge a\}$ is finite, with representative $\tau_r$ (that is, $\tau_a = \tau_r$ in the extended nonnegative reals), and $\tau_r \le T$. Then the running supremum up to $T$ splits as $$\bar X_T = \max\left(X_{\tau_r},\ X_{\tau_r} + \sup_{u \ge 0,\ \tau_r + u \le T} \big(X_{\tau_r + u} - X_{\tau_r}\big)\right).$$ The two facts used are both consequences of cadlag paths: the infimum of the hitting set is attained, so $X_{\tau_r} \ge a$; and before $\tau_r$ the path stays strictly below $a$, so the supremum over $[0, \tau_r]$ is $X_{\tau_r}$ itself. The remaining supremum over $[\tau_r, T]$ is the displayed supremum of the shifted path. No measure theory appears in this node: in node FP it is applied on the product space at $T = e$, on the almost-everywhere cadlag event supplied by the Levy process axioms, and combined with the Chapter 3 strong Markov property, which identifies the shifted path's supremum over the residual horizon with an independent copy of the supremum $Y$.
-- source:
--   Kyprianou (2006), Chapters 2, 7 and 9; node FP2 of the K1 ladder chain in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-06.

import Mathlib
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_firstPassageFactorisation_pathSupSplit :
    ∀ {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) (T : WithTop ℝ≥0) (τr : ℝ≥0),
      LevyFoundations.isCadlag (fun t => X t ω) →
      B1.firstWeakAbove X a ω = (τr : WithTop ℝ≥0) →
      (τr : WithTop ℝ≥0) ≤ T →
      B1.pathSupAt X T ω = max (X τr ω)
        (X τr ω + sSup ((fun u : ℝ≥0 => X (τr + u) ω - X τr ω) ''
          {u : ℝ≥0 | ((τr + u : ℝ≥0) : WithTop ℝ≥0) ≤ T})) := by
  sorry

end Kyprianou.Ch09
