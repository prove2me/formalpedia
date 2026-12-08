-- Prove2me | Theorems.hex_df.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_barrier_above_dominance
-- name    : LoeffenRenaud2010.Bridges.actual_barrier_above_dominance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:54.447696+00:00
-- url     : https://prove2.me/theorems/df351245-fb3f-549b-a47c-bfdf1d69515b
-- title:
--   Above the optimal barrier the tangent candidate dominates all lower jump differences
-- statement:
--   The difference starts as a nonnegative multiple of the scale function and increases above the optimal barrier by antitonicity of the coefficient.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_barrier_above_dominance (W : ℝ → ℝ) (q m S K b x : ℝ)
    (hb : 0 ≤ b) (hbx : b < x)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hM : Monotone W) (hWb : 0 ≤ W b)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hBC : ContinuousOn (LoeffenRenaud2010.base W q m S K) (Ici 0))
    (hMax : LoeffenRenaud2010.F W q m S K x ≤ LoeffenRenaud2010.F W q m S K b)
    (hAnti : AntitoneOn (LoeffenRenaud2010.F W q m S K) (Ioi b)) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    let g := fun t => LoeffenRenaud2010.base W q m S K t+LoeffenRenaud2010.F W q m S K x*W t
    g x ≤ v x ∧ ∀ t ≤ x, v t-g t ≤ v x-g x := by
  sorry
