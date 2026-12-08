-- Prove2me | Theorems.hex_ef.hex_d9.Thm_LoeffenRenaud2010_Bridges_log_concave_scale_tangent_bound
-- name    : LoeffenRenaud2010.Bridges.log_concave_scale_tangent_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:21:39.199067+00:00
-- url     : https://prove2.me/theorems/efd90fb5-74ca-56cc-8b1a-8aea59e496cd
-- title:
--   A log-concave scale lies below its exponential tangent bound
-- statement:
--   Use the supporting tangent to the logarithm above the base point and monotonicity below it.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_concave_scale_tangent_bound (W : ℝ → ℝ)
    (hp : ∀ a > 0, 0 < W a)
    (hm : MonotoneOn W (Ici 0))
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (a : ℝ) (ha : 0 < a) (hd : DifferentiableAt ℝ W a) (hda : 0 ≤ deriv W a)
    (y : ℝ) (hy : 0 ≤ y) :
    W y ≤ W a * Real.exp ((deriv W a / W a)*y) := by
  sorry
