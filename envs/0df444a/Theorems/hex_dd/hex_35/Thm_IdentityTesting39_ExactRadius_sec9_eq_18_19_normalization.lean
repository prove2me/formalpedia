-- Prove2me | Theorems.hex_dd.hex_35.Thm_IdentityTesting39_ExactRadius_sec9_eq_18_19_normalization
-- name    : IdentityTesting39.ExactRadius.sec9_eq_18_19_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:17.473427+00:00
-- url     : https://prove2.me/theorems/dd355a81-5136-5880-ad28-4479734cc8f4
-- title:
--   The deficit-preserving normalization (18)–(19)
-- statement:
--   Let $q$ be a probability vector on a finite set $\iota$, $\varepsilon>0$, and $U\in[0,\infty)^\iota$. Put $D=\sum_i(q_i-U_i)_+$, $E=\sum_i(U_i-q_i)_+$ and $Z=\sum_iU_i$. On the event $G=\{D\ge\varepsilon/2,\ E>0\}$ define
--
--   $$p_i=\min(U_i,q_i)+\frac DE\,(U_i-q_i)_+,$$
--
--   and put $p=q$ off $G$. Then $p$ is a probability vector, and on $G$
--
--   $$\operatorname{TV}(p,q)=D,\qquad \sum_i\bigl(\sqrt{p_i}-\sqrt{U_i}\bigr)^2\le\frac{2(Z-1)^2}{\varepsilon}.$$
--
--   The normalization keeps every coordinate below its reference value and rescales only the excess, so the full deficit, and hence the exact radius, is preserved; the second bound quantifies how little the normalization moves the intensities.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §9.2, displays (18), (19) and the shared-background inequality (printed p.13, PDF p.14)

import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §9.2, displays (18)–(19) and the shared-background bound (printed p.13 / PDF p.14). -/
theorem sec9_eq_18_19_normalization {ι : Type} [Fintype ι] (q U : ι → ℝ) (ε : ℝ)
    (hq : ProbabilityVector q) (hε : 0 < ε) (hU : ∀ i, 0 ≤ U i) :
    ProbabilityVector (deficitNormalization q ε U) ∧
    (GoodNormalization q ε U →
      FoundationsRL.GeneralDM.totalVariationDiscrete (deficitNormalization q ε U) q =
        totalDeficit q U ∧
      (∑ i, (Real.sqrt (deficitNormalization q ε U i) - Real.sqrt (U i))^2) ≤
        2 * (∑ i, U i - 1)^2 / ε) := by
  sorry

end IdentityTesting39.ExactRadius
