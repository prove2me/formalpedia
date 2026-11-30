-- Prove2me | Theorems.hex_f6.hex_3e.Thm_DensityHalesJewett_exists_middleBinomial_lt
-- name    : DensityHalesJewett.exists_middleBinomial_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:00:45.047665+00:00
-- url     : https://prove2.me/theorems/f63efa5a-f2b3-54e8-98fe-acc35611e7e4
-- title:
--   Density Hales Jewett: exists middle Binomial lt
-- statement:
--   Eventually the middle layer occupies less than any prescribed positive proportion of the
--   Boolean cube.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L132-L149
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L132-L149

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett

theorem DensityHalesJewett.exists_middleBinomial_lt (δ : ℝ) (hδ : 0 < δ) :
    ∃ N, ∀ n, N ≤ n → (n.choose (n / 2) : ℝ) < δ * 2 ^ n := by sorry
