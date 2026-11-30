-- Prove2me | Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp
-- name    : NUS.NearUni.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:15:25.435296+00:00
-- url     : https://prove2.me/theorems/ec2f0fc3-92b5-4668-a658-faa42d21a22b
-- title:
--   Near Uni: comp
-- statement:
--   The Near Uni construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L57-L60
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L57-L60

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.NearUni.comp {κ κ' : Type*} {v : κ → ℤ} (hv : NearUni v) {f : κ' → κ}
    (hf : Function.Injective f) : NearUni (v ∘ f) := by sorry
