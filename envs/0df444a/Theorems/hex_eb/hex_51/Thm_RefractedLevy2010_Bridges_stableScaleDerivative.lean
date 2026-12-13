-- Prove2me | Theorems.hex_eb.hex_51.Thm_RefractedLevy2010_Bridges_stableScaleDerivative
-- name    : RefractedLevy2010.Bridges.stableScaleDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:09:51.873911+00:00
-- url     : https://prove2.me/theorems/eb515492-2a44-560f-847e-a95a59b0b029
-- title:
--   Exact chain-rule derivative of the stable scale
-- statement:
--   The negative sign inside the Mittag-Leffler argument cancels the outer minus from one minus its value.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.stableScaleDerivative (α c y : ℝ) (hα : 1 < α) (hc : 0 < c) (hy : 0 < y) :
    deriv (stableScale α c) y =
      (α-1) * deriv (mittagLeffler (α-1)) (-c*y^(α-1)) * y^(α-2)  := by sorry
