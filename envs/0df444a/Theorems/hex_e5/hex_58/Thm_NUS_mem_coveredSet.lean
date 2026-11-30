-- Prove2me | Theorems.hex_e5.hex_58.Thm_NUS_mem_coveredSet
-- name    : NUS.mem_coveredSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:57.28393+00:00
-- url     : https://prove2.me/theorems/e558b16f-ecf1-474d-b6b9-0fd105327836
-- title:
--   NUS: mem covered Set
-- statement:
--   The NUS construction uses the mem covered Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L746-L749
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L746-L749

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem NUS.mem_coveredSet {R : Finset (Configuration V)} {σ ω : V → Bool} {v : V} :
    v ∈ coveredSet R σ ω ↔ σ v = false ∧ ∃ u ∈ covSet R v, ω u = true := by sorry
