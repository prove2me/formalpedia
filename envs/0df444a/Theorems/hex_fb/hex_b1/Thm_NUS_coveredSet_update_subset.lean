-- Prove2me | Theorems.hex_fb.hex_b1.Thm_NUS_coveredSet_update_subset
-- name    : NUS.coveredSet_update_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:48:01.352604+00:00
-- url     : https://prove2.me/theorems/fbb183ef-0f0e-5623-995d-93e6f1282608
-- title:
--   NUS: covered Set update subset
-- statement:
--   The NUS construction uses the covered Set update subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L751-L760
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L751-L760

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.coveredSet_update_subset (R : Finset (Configuration V)) (σ ω : V → Bool) (u : V) :
    coveredSet R σ (Function.update ω u false) ⊆ coveredSet R σ ω := by sorry
