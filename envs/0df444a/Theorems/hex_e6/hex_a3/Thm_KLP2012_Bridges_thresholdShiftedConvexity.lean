-- Prove2me | Theorems.hex_e6.hex_a3.Thm_KLP2012_Bridges_thresholdShiftedConvexity
-- name    : KLP2012.Bridges.thresholdShiftedConvexity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:19:38.380259+00:00
-- url     : https://prove2.me/theorems/e6a37b12-ed48-5a15-ae83-e4f5322def1d
-- title:
--   The exponentially shifted average preserves strict convexity of the positive-reserve slope
-- statement:
--   The exponentially shifted average preserves strict convexity of the positive-reserve slope.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.thresholdShiftedConvexity (D : ℝ → ℝ) (r : ℝ) (hr : 0<r)
    (hD : StrictConvexOn ℝ (Ioi 0) D)
    (hI : IntegrableOn (fun u=>Real.exp (-r*u)*D u) (Ioi 0)) :
    StrictConvexOn ℝ (Ici 0) (fun b=>r*Real.exp (r*b)*∫ y in Ioi b,Real.exp (-r*y)*D y)  := by sorry
