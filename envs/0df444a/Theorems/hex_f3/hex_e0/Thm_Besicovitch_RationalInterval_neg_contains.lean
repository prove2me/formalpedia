-- Prove2me | Theorems.hex_f3.hex_e0.Thm_Besicovitch_RationalInterval_neg_contains
-- name    : Besicovitch.RationalInterval.neg_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:55.38563+00:00
-- url     : https://prove2.me/theorems/f3e05d77-2ae9-51e7-84c6-e5f87e95291c
-- title:
--   Rational Interval: neg contains
-- statement:
--   The Rational Interval construction uses the neg contains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L83-L85
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L83-L85

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval

theorem Besicovitch.RationalInterval.neg_contains {I : RationalInterval} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by sorry
