-- Prove2me | Theorems.hex_f5.hex_f5.Thm_DensityHalesJewett_average_density_fiber
-- name    : DensityHalesJewett.average_density_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:41:11.96613+00:00
-- url     : https://prove2.me/theorems/f5f53060-5d90-401b-95d6-b101ad6ab67c
-- title:
--   Density Hales Jewett: average density fiber
-- statement:
--   Uniform density is the average of the uniform densities of the fibers.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Word.lean#L45-L55
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Word.lean#L45-L55

module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_ad.hex_56.Def_DensityHalesJewett_Word
set_option autoImplicit true
@[expose] public section
public section
open Finset
open scoped BigOperators
open DensityHalesJewett

theorem DensityHalesJewett.average_density_fiber {α ι κ : Type*} [Fintype (ι → α)] [Fintype (κ → α)]
    [Fintype (ι ⊕ κ → α)] [DecidableEq (ι ⊕ κ → α)]
    (A : Finset (ι ⊕ κ → α)) :
    (𝔼 x : ι → α, ((fiber A x).dens : ℝ)) = (A.dens : ℝ) := by sorry
