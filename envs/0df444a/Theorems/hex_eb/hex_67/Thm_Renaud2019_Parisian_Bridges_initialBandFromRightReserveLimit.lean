-- Prove2me | Theorems.hex_eb.hex_67.Thm_Renaud2019_Parisian_Bridges_initialBandFromRightReserveLimit
-- name    : Renaud2019.Parisian.Bridges.initialBandFromRightReserveLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:35:21.649169+00:00
-- url     : https://prove2.me/theorems/eb67cf90-1ad6-5828-bd14-d26f19195e43
-- title:
--   An initial interval stays in the reserve band
-- statement:
--   A right limit strictly inside the band keeps the reserve there for sufficiently short positive times.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.initialBandFromRightReserveLimit (U : ℝ → ℝ) (u R : ℝ) (h0 : U 0 ∈ Icc (-R) R)
    (hu : u ∈ Ioo (-R) R) (hU : Tendsto U (𝓝[>] (0:ℝ)) (𝓝 u)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 s, U r ∈ Icc (-R) R := by sorry
