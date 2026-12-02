-- Prove2me | Theorems.hex_fc.hex_07.Thm_Besicovitch_RadicalExpression_enclosure_sound
-- name    : Besicovitch.RadicalExpression.enclosure_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:15:06.143152+00:00
-- url     : https://prove2.me/theorems/fc07d344-0e06-5675-9ebd-b373975df360
-- title:
--   Radical Expression: enclosure sound
-- statement:
--   Every successful radical enclosure contains the real value of the expression.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean#L86-L169
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean#L86-L169

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Theorems.hex_6a.hex_93.Thm_Besicovitch_RationalExpression_enclosure_sound

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RadicalExpression

theorem Besicovitch.RadicalExpression.enclosure_sound {n : ℕ} {f : RadicalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ}
    (hx : ∀ i, (X i).Contains (x i)) {I : RationalInterval} (hI : f.enclosure X = some I) :
    I.Contains (f.eval x) := by sorry
