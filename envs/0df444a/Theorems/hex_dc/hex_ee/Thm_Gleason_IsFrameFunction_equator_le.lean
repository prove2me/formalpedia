-- Prove2me | Theorems.hex_dc.hex_ee.Thm_Gleason_IsFrameFunction_equator_le
-- name    : Gleason.IsFrameFunction.equator_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:35:28.495217+00:00
-- url     : https://prove2.me/theorems/dcee3520-2eeb-4e37-af74-e816bf0fa3b8
-- title:
--   Is Frame Function: equator le
-- statement:
--   **The equator value is the minimum** (CKM §4, from P4 at the pole): if `f p = sup f` and
--   `f = m` on the equator of `p`, then `m ≤ f u` for every unit `u`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L135-L143
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L135-L143

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.IsFrameFunction.equator_le (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) (hE : ∀ e ∈ equator p, f e = m)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) : m ≤ f u := by sorry
