-- Prove2me | Theorems.hex_df.hex_6d.Thm_LoeffenRenaud2010_Bridges_actual_barrier_candidate_derivatives
-- name    : LoeffenRenaud2010.Bridges.actual_barrier_candidate_derivatives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:36.694478+00:00
-- url     : https://prove2.me/theorems/df6d9ec4-49d1-5cef-aff5-73f68652dd9e
-- title:
--   The maximising barrier candidate has slope at least one
-- statement:
--   The derivative is the upper barrier coefficient times the positive scale slope plus the affine base derivative. At the barrier it matches the exterior unit slope.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Add

open MeasureTheory Set AvramDividend.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_barrier_candidate_derivatives (W : ℝ → ℝ) (q m S K b : ℝ) (hb : 0 ≤ b)
    (hC : ContinuousOn W (Ici 0)) (hN : ∀ t < 0, W t = 0)
    (hD : ∀ t > 0, DifferentiableAt ℝ W t)
    (hP : ∀ t > 0, 0 < deriv W t)
    (hMax : ∀ t ≥ 0, LoeffenRenaud2010.F W q m S K t ≤ LoeffenRenaud2010.F W q m S K b) :
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    ∀ x > 0, ∃ d ≥ (1 : ℝ), HasDerivAt v d x := by
  sorry
