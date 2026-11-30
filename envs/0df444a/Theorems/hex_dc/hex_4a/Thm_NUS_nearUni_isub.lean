-- Prove2me | Theorems.hex_dc.hex_4a.Thm_NUS_nearUni_isub
-- name    : NUS.nearUni_isub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:16:31.83751+00:00
-- url     : https://prove2.me/theorems/dc4a96e9-d062-4018-ae3e-70a925912be2
-- title:
--   NUS: near Uni isub
-- statement:
--   The difference of two indicator vectors, pulled back along an injective map, is
--   near-unimodular.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L72-L102
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L72-L102

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.nearUni_isub {α : Type*} [DecidableEq α] {κ : Type*} {a b : α} {f : κ → α}
    (hf : Function.Injective f) :
    NearUni (fun c => isub a b (f c)) := by sorry
