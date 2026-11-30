-- Prove2me | Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
-- name    : Gleason.invSqrtTwo_im
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:47:19.995553+00:00
-- url     : https://prove2.me/theorems/f70629c3-f57c-5f94-8129-5810e34321c5
-- title:
--   Gleason: inv Sqrt Two im
-- statement:
--   The Gleason construction uses the inv Sqrt Two im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L66-L66
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L66-L66

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}

theorem Gleason.invSqrtTwo_im : invSqrtTwo.im = 0 := by sorry

attribute [defeq] Gleason.invSqrtTwo_im
