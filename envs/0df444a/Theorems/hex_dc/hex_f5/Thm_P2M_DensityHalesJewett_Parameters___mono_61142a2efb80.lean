-- Prove2me | Theorems.hex_dc.hex_f5.Thm_P2M_DensityHalesJewett_Parameters___mono_61142a2efb80
-- name    : P2M_DensityHalesJewett_Parameters___mono_61142a2efb80
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:22.776499+00:00
-- url     : https://prove2.me/theorems/dcf56042-938a-58e4-b951-eb732506a575
-- title:
--   P2 M Density Hales Jewett Parameters   mono 61142a2efb80: P2 M Density Hales Jewett Parameters   mono 61142a2efb80
-- statement:
--   The threshold is monotone even when the density Hales--Jewett assertion is unavailable.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L93-L103
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L93-L103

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

theorem P2M_DensityHalesJewett_Parameters___mono_61142a2efb80 {k : ℕ} (hk : 2 ≤ k) {δ ρ : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) : θ k δ ≤ θ k ρ := by sorry

alias «DensityHalesJewett».«Parameters».«θ_mono» := P2M_DensityHalesJewett_Parameters___mono_61142a2efb80
