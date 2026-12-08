-- Prove2me | Theorems.hex_f1.hex_4a.Thm_LoeffenRenaud2010_Bridges_log_concave_slope_limit_at_positive_origin
-- name    : LoeffenRenaud2010.Bridges.log_concave_slope_limit_at_positive_origin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:23:09.778631+00:00
-- url     : https://prove2.me/theorems/f14a8c51-f840-59f9-9098-55def581edba
-- title:
--   A log-concave function with positive origin value has an extended right derivative limit
-- statement:
--   The logarithmic derivative is antitone and admits an extended limit from the right. Multiplication by the finite positive origin value is continuous even at infinite slope.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.LiminfLimsup

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_concave_slope_limit_at_positive_origin (W : ℝ → ℝ)
    (h0 : 0 < W 0)
    (hc : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W 0)))
    (hp : ∀ a > 0, 0 < W a)
    (hd : ∀ a > 0, DifferentiableAt ℝ W a)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x))) :
    Tendsto (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (liminf (fun x => ((deriv W x : ℝ) : EReal)) (𝓝[>] (0 : ℝ)))) := by
  sorry
