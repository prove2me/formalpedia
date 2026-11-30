-- Prove2me | Theorems.hex_e3.hex_8b.Thm_Gleason_Frame_inner_p_rot_r
-- name    : Gleason.Frame.inner_p_rot_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:12.742131+00:00
-- url     : https://prove2.me/theorems/e38b1b47-ad79-5c9c-b4d4-42d04852aaa6
-- title:
--   Frame: inner p rot r
-- statement:
--   The rotation about `r` in frame coordinates: `(x, y, z) ↦ (−y, x, z)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L170-L172
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L170-L172

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F

theorem Gleason.Frame.inner_p_rot_r (s : EuclideanSpace ℝ (Fin 3)) : ⟪p, rot r s⟫_ℝ = -⟪q, s⟫_ℝ := by sorry
