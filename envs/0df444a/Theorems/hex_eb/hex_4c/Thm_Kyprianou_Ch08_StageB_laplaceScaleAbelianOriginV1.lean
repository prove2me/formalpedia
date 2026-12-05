-- Prove2me | Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
-- name    : Kyprianou.Ch08.StageB.laplaceScaleAbelianOriginV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:40:33.253517+00:00
-- url     : https://prove2.me/theorems/eb4c1822-2011-51de-856a-db1c63b6ee4a
-- title:
--   Scaled Laplace transform at the scale origin
-- statement:
--   The stated pathwise barrier or analytic limit property.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Topology
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.laplaceScaleAbelianOriginV1 (W : ℝ → ℝ) (hWm : Measurable W)
    (hWc : ContinuousWithinAt W (Ici (0 : ℝ)) 0)
    (hWpos : ∀ x ≥ 0, 0 ≤ W x) (hMono : MonotoneOn W (Ici (0 : ℝ)))
    (b : ℝ) (hb : 0 < b)
    (hI : IntegrableOn (fun x => Real.exp (-b*x)*W x) (Ioi (0 : ℝ)) volume) :
    Tendsto (fun β : ℝ => β * (∫ x in Ioi (0 : ℝ), Real.exp (-β*x)*W x)) atTop (𝓝 (W 0)) := by sorry
