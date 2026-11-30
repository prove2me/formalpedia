-- Prove2me | Theorems.hex_fe.hex_7c.Thm_Gleason_Frame_cross_q_p
-- name    : Gleason.Frame.cross_q_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:42.265666+00:00
-- url     : https://prove2.me/theorems/fe7c2ddc-117e-4950-aef7-b57421b3579d
-- title:
--   Frame: cross q p
-- statement:
--   The table: `q × p = −r`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L122-L124
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L122-L124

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

theorem Gleason.Frame.cross_q_p : cross q p = -r := by sorry
