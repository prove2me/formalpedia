-- Prove2me | Theorems.hex_f8.hex_42.Thm_OAI_Problem310_gridBadCenters_period_subset
-- name    : OAI.Problem310.gridBadCenters_period_subset
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T05:20:59.582698+00:00
-- url     : https://prove2.me/theorems/f84265be-fad8-4479-8d48-4a8ad0dd9570
-- title:
--   Within one period, grid-crossing centers lie in $q$ intervals of length $\delta$
-- statement:
--   For a natural number $q$ and a real number $\delta$, let
--   $$
--   B(q,\delta)=\bigcup_{k\in\mathbb{Z}}\Bigl[\frac kq-\delta,\ \frac kq\Bigr)
--   $$
--   be the set of **bad centers**, i.e. the points $x$ whose displacement interval $(x,x+\delta]$ contains a grid point $k/q$.
--
--   Let $q\ge1$ be an integer and $\delta\le1/q$ a real number. Then
--
--   $$
--   B(q,\delta)\cap[0,1)\subseteq\bigcup_{i=0}^{q-1}\Bigl[\frac{i+1}{q}-\delta,\ \frac{i+1}{q}\Bigr).
--   $$
--
--   In other words, a center in the half-open period $[0,1)$ can only cross one of the $q$ grid points $1/q,2/q,\dots,q/q=1$, provided the displacement $\delta$ is at most one cell width. Since the right-hand side consists of $q$ intervals of length $\delta$ (when $\delta\ge0$), this yields the density bound $\lambda\bigl(B(q,\delta)\cap[0,1)\bigr)\le q\delta$ for Lebesgue measure $\lambda$.
--
--   **Formalization Note** The set is `gridBadCenters q δ`; the union on the right is indexed by $i\in\{0,\dots,q-1\}$ (`Fin q`). No sign condition on $\delta$ is assumed; for $\delta\le0$ the left-hand side is empty.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MeasureTheory/DyadicAvoidance/GridMeasure.lean#L51-L81

import Mathlib
import Definitions.hex_d8.hex_a0.Def_DyadicAvoidance
import Definitions.hex_5c.hex_91.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicBasic
import Definitions.hex_74.hex_80.Def_OAI_MeasureTheory_DyadicAvoidance_GridSeparation
import Definitions.hex_48.hex_d5.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteTableModel
import Definitions.hex_0f.hex_2a.Def_OAI_MeasureTheory_DyadicAvoidance_OrderedRouting
import Definitions.hex_4c.hex_0b.Def_OAI_MeasureTheory_DyadicAvoidance_RoutingPath
import Definitions.hex_67.hex_1d.Def_OAI_MeasureTheory_DyadicAvoidance_CenterRouteExposure
import Definitions.hex_63.hex_75.Def_OAI_MeasureTheory_DyadicAvoidance_ExceptionalCenters
import Definitions.hex_a0.hex_a6.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFailureBound
import Definitions.hex_32.hex_ba.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefault
import Definitions.hex_9e.hex_6e.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteLabelMeasures
import Definitions.hex_1d.hex_e7.Def_OAI_MeasureTheory_DyadicAvoidance_CenterFirstDefault
import Definitions.hex_da.hex_73.Def_OAI_MeasureTheory_DyadicAvoidance_RandomSetDensity
import Definitions.hex_0b.hex_38.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedSetDensity
import Definitions.hex_c6.hex_c9.Def_OAI_MeasureTheory_DyadicAvoidance_RoutedExposure
import Definitions.hex_7a.hex_1f.Def_OAI_MeasureTheory_DyadicAvoidance_FirstDefaultSelection
import Definitions.hex_e2.hex_d7.Def_OAI_MeasureTheory_DyadicAvoidance_FiniteLocalPredicate
import Definitions.hex_95.hex_54.Def_OAI_MeasureTheory_DyadicAvoidance_WindowData
import Definitions.hex_50.hex_23.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTableModel
import Definitions.hex_b8.hex_46.Def_OAI_MeasureTheory_DyadicAvoidance_StableRoutingBridge
import Definitions.hex_76.hex_61.Def_OAI_MeasureTheory_DyadicAvoidance_WindowExceptionalTransfer
import Definitions.hex_0c.hex_55.Def_OAI_MeasureTheory_DyadicAvoidance_TrialAddresses
import Definitions.hex_19.hex_0e.Def_OAI_MeasureTheory_DyadicAvoidance_WindowTrialAddresses
import Definitions.hex_03.hex_6f.Def_OAI_MeasureTheory_DyadicAvoidance_ConcreteWindowAtom
import Definitions.hex_20.hex_07.Def_OAI_MeasureTheory_DyadicAvoidance_PeriodicEnvelope
import Definitions.hex_d2.hex_8c.Def_OAI_MeasureTheory_DyadicAvoidance_GlobalFromPeriodic
import Definitions.hex_4d.hex_0f.Def_OAI_MeasureTheory_DyadicAvoidance_GridGeometry
import Definitions.hex_b3.hex_fe.Def_OAI_MeasureTheory_DyadicAvoidance_GridMeasure

open OAI OAI.Problem310
universe u_ι
open MeasureTheory Set

theorem OAI.Problem310.gridBadCenters_period_subset (q : ℕ) (hq : 0 < q) {δ : ℝ}
    (hδ : δ ≤ (q : ℝ)⁻¹) :
    gridBadCenters q δ ∩ Ico (0 : ℝ) 1 ⊆
      ⋃ i : Fin q, Ico (((i.val + 1 : ℕ) : ℝ) / q - δ)
        (((i.val + 1 : ℕ) : ℝ) / q) := by sorry
