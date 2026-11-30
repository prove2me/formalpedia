-- Prove2me | Theorems.hex_f2.hex_69.Thm_P2M_DensityHalesJewett_Parameters___lt___div_two_78cb3efbfa1f
-- name    : P2M_DensityHalesJewett_Parameters___lt___div_two_78cb3efbfa1f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:37.08013+00:00
-- url     : https://prove2.me/theorems/f2693945-2bd8-5800-b24e-5966ae4ecf27
-- title:
--   P2 M Density Hales Jewett Parameters   lt   div two 78cb3efbfa1f: P2 M Density Hales Jewett Parameters   lt   div two 78cb3efbfa1f
-- statement:
--   The P2 M Density Hales Jewett Parameters   lt   div two 78cb3efbfa1f construction uses the P2 M Density Hales Jewett Parameters   lt   div two 78cb3efbfa1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L159-L163
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L159-L163

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters

theorem P2M_DensityHalesJewett_Parameters___lt___div_two_78cb3efbfa1f {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    η k δ < θ k δ / 2 := by sorry

alias «DensityHalesJewett».«Parameters».«η_lt_θ_div_two» := P2M_DensityHalesJewett_Parameters___lt___div_two_78cb3efbfa1f
