-- Prove2me | Theorems.hex_ff.hex_98.Thm_Besicovitch_one_lt_barC_and_barC_lt_two
-- name    : Besicovitch.one_lt_barC_and_barC_lt_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:16:16.34605+00:00
-- url     : https://prove2.me/theorems/ff98f5a7-a976-5e94-880a-f120bb8d0a55
-- title:
--   Besicovitch: one lt bar C and bar C lt two
-- statement:
--   The rational chord is a genuine chord of the unit disk.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L46-L47
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean#L46-L47

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.one_lt_barC_and_barC_lt_two : 1 < barC ∧ barC < 2 := by sorry
