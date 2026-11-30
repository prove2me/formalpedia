-- Prove2me | Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
-- name    : DensityHalesJewett.mem_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:41:08.532305+00:00
-- url     : https://prove2.me/theorems/f7d12835-57d0-5105-b382-68fe8a2a861d
-- title:
--   Density Hales Jewett: mem fiber
-- statement:
--   The Density Hales Jewett construction uses the mem fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Word.lean#L39-L42
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Word.lean#L39-L42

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

theorem DensityHalesJewett.mem_fiber {α ι κ : Type*} [Fintype (κ → α)] [DecidableEq (ι ⊕ κ → α)]
    {A : Finset (ι ⊕ κ → α)} {x : ι → α} {y : κ → α} :
    y ∈ fiber A x ↔ Sum.elim x y ∈ A := by sorry
