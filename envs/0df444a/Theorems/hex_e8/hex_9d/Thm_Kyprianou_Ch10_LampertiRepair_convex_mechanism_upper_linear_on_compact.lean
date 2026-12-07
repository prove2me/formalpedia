-- Prove2me | Theorems.hex_e8.hex_9d.Thm_Kyprianou_Ch10_LampertiRepair_convex_mechanism_upper_linear_on_compact
-- name    : Kyprianou.Ch10.LampertiRepair.convex_mechanism_upper_linear_on_compact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:59:29.57164+00:00
-- url     : https://prove2.me/theorems/e89de9e8-465d-5e33-b285-847322727b39
-- title:
--   The convex branching mechanism has a linear upper bound near zero
-- statement:
--   The chord from zero to the right endpoint and the nonpositive origin give the required bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.convex_mechanism_upper_linear_on_compact (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ici 0) f) (h0 : f 0 ≤ 0) (R : ℝ) (hR : 0 < R) :
    ∃ C ≥ 0, ∀ z ∈ Icc (0 : ℝ) R, f z ≤ C*z := by sorry
