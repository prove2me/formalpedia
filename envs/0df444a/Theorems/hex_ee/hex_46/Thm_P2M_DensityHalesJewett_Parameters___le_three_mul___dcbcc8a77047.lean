-- Prove2me | Theorems.hex_ee.hex_46.Thm_P2M_DensityHalesJewett_Parameters___le_three_mul___dcbcc8a77047
-- name    : P2M_DensityHalesJewett_Parameters___le_three_mul___dcbcc8a77047
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:35.531378+00:00
-- url     : https://prove2.me/theorems/ee46f40b-9331-47b4-8546-bf22b206bda7
-- title:
--   P2 M Density Hales Jewett Parameters   le three mul   dcbcc8a77047: P2 M Density Hales Jewett Parameters   le three mul   dcbcc8a77047
-- statement:
--   The P2 M Density Hales Jewett Parameters   le three mul   dcbcc8a77047 construction uses the P2 M Density Hales Jewett Parameters   le three mul   dcbcc8a77047 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L173-L175
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/Parameters.lean#L173-L175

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

theorem P2M_DensityHalesJewett_Parameters___le_three_mul___dcbcc8a77047 (k : ℕ) (δ : ℝ) : γ k δ ≤ 3 * η k δ := by sorry

alias «DensityHalesJewett».«Parameters».«γ_le_three_mul_η» := P2M_DensityHalesJewett_Parameters___le_three_mul___dcbcc8a77047
