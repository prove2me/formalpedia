-- Prove2me | Theorems.hex_eb.hex_e3.Thm_Noba2021_Bridges_firstCoalescenceOn
-- name    : Noba2021.Bridges.firstCoalescenceOn
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:13:03.115691+00:00
-- url     : https://prove2.me/theorems/ebe315dc-5152-5955-bc60-8e013337b7d2
-- title:
--   First zero of a nonnegative right-continuous reserve gap
-- statement:
--   If the reserve gap reaches zero, it has a first such time on the interval.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.firstCoalescenceOn (d : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hD : ∀ u ∈ Icc s t, 0 ≤ d u)
    (hR : ∀ u, ContinuousWithinAt d (Ici u) u) :
    (∀ u ∈ Icc s t, 0 < d u) ∨ ∃ r ∈ Icc s t,
      d r = 0 ∧ ∀ u ∈ Ico s r, 0 < d u := by sorry
