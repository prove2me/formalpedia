-- Prove2me | Theorems.hex_ee.hex_3c.Thm_DensityHalesJewett_exists_dense_prefixCoordinateWord
-- name    : DensityHalesJewett.exists_dense_prefixCoordinateWord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:00:57.302433+00:00
-- url     : https://prove2.me/theorems/ee3c2cc4-ba13-5bee-90cb-b7932752a33e
-- title:
--   Density Hales Jewett: exists dense prefix Coordinate Word
-- statement:
--   Some fixed suffix leaves a first-coordinate fiber at least as dense as the ambient family.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L256-L285
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Main.lean#L256-L285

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

theorem DensityHalesJewett.exists_dense_prefixCoordinateWord {k m n : ℕ} (hmn : m ≤ n)
    (A : Finset (Fin n → Fin (k + 1))) :
    ∃ y : Fin (n - m) → Fin (k + 1),
      (A.dens : ℝ) ≤
        ((Finset.univ.filter fun x : Fin m → Fin (k + 1) ↦
          prefixCoordinateWord hmn x y ∈ A).dens : ℝ) := by sorry
