-- Prove2me | Theorems.hex_ee.hex_a8.Thm_ScreeningFrontiers_oie_facts
-- name    : ScreeningFrontiers.oie_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:17.615246+00:00
-- url     : https://prove2.me/theorems/eea87c14-a685-55b3-82fa-90ce27a9531c
-- title:
--   A menu with ordered incremental elasticities is a chain with strict increasing differences
-- statement:
--   In the main model, let $Y$ be a menu that contains the outside option $\varnothing$ and has the ordered incremental elasticity property: it is strictly ordered by surplus, its incremental demand curves slope downward, and the log-derivatives of successive increments strictly increase. Then:
--
--   1. $Y$ is totally ordered by the surplus order;
--   2. $\varnothing$ is its least element;
--   3. $v(y,t) - v(x,t)$ is strictly increasing in $t$ whenever $x \preceq_{surplus} y$ and $x \ne y$.
--
--   These are the structural facts behind (A.4) in the proof of Theorem 4 and the strong-frontier arguments.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 3.2, eq. (7) and footnote 17, p. 16; (A.4), p. 68

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **A menu with the ordered incremental elasticity property is a chain with strict increasing
differences** (arXiv:2602.20087v2, Section 3.2, eq. (7) and footnote 17, p. 16, and (A.4), p. 68).
In the main model, if a menu `Y` containing the outside option has the ordered incremental
elasticity property, then it is totally ordered by the surplus order, the outside option is its
least element, and `v(y,t) − v(x,t)` is strictly increasing in `t` whenever `x` precedes `y ≠ x`. -/
theorem oie_facts {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X)
    (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt) (Y : Set X) (hoY : o ∈ Y)
    (hOIE : HasOIE v vt tl th Y) :
    IsTotalOn (surplusLE v tl th) Y ∧ (∀ y ∈ Y, surplusLE v tl th o y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, surplusLE v tl th x y → x ≠ y →
        StrictMonoOn (fun t => v y t - v x t) (Icc tl th) := by sorry

end ScreeningFrontiers
