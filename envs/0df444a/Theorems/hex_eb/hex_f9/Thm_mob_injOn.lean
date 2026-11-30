-- Prove2me | Theorems.hex_eb.hex_f9.Thm_mob_injOn
-- name    : mob_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:29.196307+00:00
-- url     : https://prove2.me/theorems/ebf9e987-64f9-5a35-8597-268f78aa4973
-- title:
--   mob inj On: mob inj On
-- statement:
--   The mob inj On construction uses the mob inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2230-L2233
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2230-L2233

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem mob_injOn {a : ℂ} (ha : ‖a‖ < 1) : Set.InjOn (mob a) (ball 0 1) := by sorry
