-- Prove2me | Theorems.hex_ef.hex_bf.Thm_Gleason_Frame_hrq
-- name    : Gleason.Frame.hrq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:00.947074+00:00
-- url     : https://prove2.me/theorems/efbfb095-eff3-5a31-80ec-1b9cb3d8925d
-- title:
--   Frame: hrq
-- statement:
--   The Frame construction uses the hrq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L110-L110
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L110-L110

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

theorem Gleason.Frame.hrq : ⟪r, q⟫_ℝ = 0 := by sorry
