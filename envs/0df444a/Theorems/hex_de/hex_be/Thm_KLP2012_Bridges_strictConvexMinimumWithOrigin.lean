-- Prove2me | Theorems.hex_de.hex_be.Thm_KLP2012_Bridges_strictConvexMinimumWithOrigin
-- name    : KLP2012.Bridges.strictConvexMinimumWithOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:31:52.33543+00:00
-- url     : https://prove2.me/theorems/debe1d0e-f3d7-5099-a05c-fe05269c85e7
-- title:
--   Strict convexity and coercivity give the scale-slope minimum with its exact right endpoint
-- statement:
--   Strict convexity and coercivity give the scale-slope minimum with its exact right endpoint.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.strictConvexMinimumWithOrigin (D : ℝ → ℝ) (hC : ContinuousOn D (Ioi 0))
    (hS : StrictConvexOn ℝ (Ioi 0) D) (hT : Tendsto D atTop atTop)
    (hPos : ∀ x>0,0<D x) (h0 : D 0≤0) :
    let L := Filter.liminf (fun z=>ENNReal.ofReal (D z)) (𝓝[>] (0:ℝ))
    let G (x : ℝ) := if x=0 then L else ENNReal.ofReal (D x)
    let M : Set ℝ := {a | 0≤a ∧ ∀ x≥0,G a≤G x}
    IsGreatest M (sSup M) ∧
      (∀ x y : ℝ,0<x → x<y → y ≤ sSup M → D y<D x) ∧
      (∀ x y : ℝ,sSup M ≤ x → x<y → D x<D y)  := by sorry
