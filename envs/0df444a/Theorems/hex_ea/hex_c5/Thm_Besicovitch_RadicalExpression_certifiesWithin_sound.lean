-- Prove2me | Theorems.hex_ea.hex_c5.Thm_Besicovitch_RadicalExpression_certifiesWithin_sound
-- name    : Besicovitch.RadicalExpression.certifiesWithin_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:54.324611+00:00
-- url     : https://prove2.me/theorems/eac56691-6b3e-5c55-bb2a-659dc308988a
-- title:
--   Radical Expression: certifies Within sound
-- statement:
--   A successful Boolean certificate encloses the real value of the expression.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean#L193-L208
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean#L193-L208

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RadicalExpression

theorem Besicovitch.RadicalExpression.certifiesWithin_sound {n : ℕ} {f : RadicalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ} (hx : ∀ i, (X i).Contains (x i))
    {target : RationalInterval} (h : f.certifiesWithin X target = true) :
    target.Contains (f.eval x) := by sorry
