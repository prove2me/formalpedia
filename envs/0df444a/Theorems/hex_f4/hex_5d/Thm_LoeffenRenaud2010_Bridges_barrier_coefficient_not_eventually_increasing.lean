-- Prove2me | Theorems.hex_f4.hex_5d.Thm_LoeffenRenaud2010_Bridges_barrier_coefficient_not_eventually_increasing
-- name    : LoeffenRenaud2010.Bridges.barrier_coefficient_not_eventually_increasing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:25:23.1494+00:00
-- url     : https://prove2.me/theorems/f45da87a-d91e-589a-a58c-86627073674d
-- title:
--   A bounded affine base forces the barrier coefficient above its limiting value
-- statement:
--   If the ratio stayed below its limit, its corrected primitive would have slope at least one on a whole tail, contradicting convergence to a finite constant.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_coefficient_not_eventually_increasing (F U V A : ℝ → ℝ) (L l : ℝ)
    (hF : Tendsto F atTop (𝓝 L)) (hU : Tendsto U atTop (𝓝 l))
    (hder : ∀ x > (0 : ℝ), HasDerivAt U (A x + L * V x) x)
    (hV : ∀ x > (0 : ℝ), 0 < V x)
    (hRatio : ∀ x > (0 : ℝ), F x = (1 - A x) / V x) :
    (∀ R > (0 : ℝ), ∃ x > R, L < F x) ∧
    (∀ R > (0 : ℝ), ¬ MonotoneOn F (Ioi R)) := by
  sorry
