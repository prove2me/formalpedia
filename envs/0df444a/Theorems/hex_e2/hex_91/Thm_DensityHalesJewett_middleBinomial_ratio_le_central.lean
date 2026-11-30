-- Prove2me | Theorems.hex_e2.hex_91.Thm_DensityHalesJewett_middleBinomial_ratio_le_central
-- name    : DensityHalesJewett.middleBinomial_ratio_le_central
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:01:15.350184+00:00
-- url     : https://prove2.me/theorems/e291acb3-e5a2-471f-9772-960b70603d56
-- title:
--   Density Hales Jewett: middle Binomial ratio le central
-- statement:
--   Reduce the normalized middle binomial coefficient in any dimension to the central coefficient
--   in half that dimension.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L102-L128
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L102-L128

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

theorem DensityHalesJewett.middleBinomial_ratio_le_central (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤
      (Nat.centralBinom (n / 2) : ℝ) / 4 ^ (n / 2) := by sorry
