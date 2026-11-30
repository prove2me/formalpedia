-- Prove2me | Theorems.hex_f9.hex_d1.Thm_NUS_exists_minimal
-- name    : NUS.exists_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:50:39.405775+00:00
-- url     : https://prove2.me/theorems/f9d16e21-f4d3-4fd0-8303-7e7d97f8ee4c
-- title:
--   NUS: exists minimal
-- statement:
--   Every set having no unique sum (of size at least two) contains an inclusion-minimal
--   subset with the same properties.  This is the reduction made at the start of the proof
--   of Theorem 1.2.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L60-L72
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L60-L72

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]

theorem NUS.exists_minimal (A : Finset G) :
    2 ≤ A.card → HasNoUniqueSum A →
      ∃ B, B ⊆ A ∧ 2 ≤ B.card ∧ HasNoUniqueSum B ∧
        ∀ C, C ⊂ B → 2 ≤ C.card → ¬HasNoUniqueSum C := by sorry
