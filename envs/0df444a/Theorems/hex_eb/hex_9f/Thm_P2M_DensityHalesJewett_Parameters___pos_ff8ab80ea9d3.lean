-- Prove2me | Theorems.hex_eb.hex_9f.Thm_P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3
-- name    : P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:08.268486+00:00
-- url     : https://prove2.me/theorems/eb9f6ff6-bc1f-59ce-b3ab-af87f734c988
-- title:
--   P2 M Density Hales Jewett Parameters   pos ff8ab80ea9d3: P2 M Density Hales Jewett Parameters   pos ff8ab80ea9d3
-- statement:
--   The P2 M Density Hales Jewett Parameters   pos ff8ab80ea9d3 construction uses the P2 M Density Hales Jewett Parameters   pos ff8ab80ea9d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L155-L157
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L155-L157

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

theorem P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3 {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) : 0 < γ k δ := by sorry

alias «DensityHalesJewett».«Parameters».«γ_pos» := P2M_DensityHalesJewett_Parameters___pos_ff8ab80ea9d3
