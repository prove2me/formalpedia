-- Prove2me | Theorems.hex_fb.hex_4f.Thm_Gleason_isFrameFunction_quadFrame
-- name    : Gleason.isFrameFunction_quadFrame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:23:59.362962+00:00
-- url     : https://prove2.me/theorems/fb4f0860-33c6-47be-96d9-cd6c78631dbb
-- title:
--   Gleason: is Frame Function quad Frame
-- statement:
--   The Gleason construction uses the is Frame Function quad Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L262-L268
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L262-L268

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {M α m W : ℝ}
include F

theorem Gleason.isFrameFunction_quadFrame : IsFrameFunction ℝ (quadFrame M α m p q r) (M + α + m) := by sorry
