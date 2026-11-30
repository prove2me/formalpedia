-- Prove2me | Theorems.hex_f5.hex_74.Thm_NUS_m_spec
-- name    : NUS.m_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:31:15.079114+00:00
-- url     : https://prove2.me/theorems/f5746864-4020-4caf-b1bf-feafdeee91e8
-- title:
--   NUS: m spec
-- statement:
--   For odd primes the defining set of `m p` is nonempty, hence the infimum is attained.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L120-L128
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L120-L128

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]

theorem NUS.m_spec (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ A : Finset (ZMod p), A.card = m p ∧ 2 ≤ m p ∧ HasNoUniqueSum A := by sorry
