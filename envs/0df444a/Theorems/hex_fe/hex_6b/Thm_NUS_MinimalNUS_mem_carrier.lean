-- Prove2me | Theorems.hex_fe.hex_6b.Thm_NUS_MinimalNUS_mem_carrier
-- name    : NUS.MinimalNUS.mem_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:00:08.932367+00:00
-- url     : https://prove2.me/theorems/fe6b997a-3f50-4450-8b1b-f4c9fa072322
-- title:
--   Minimal NUS: mem carrier
-- statement:
--   The Minimal NUS construction uses the mem carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L72-L73
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L72-L73

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.mem_carrier (i : Fin n) : S.a i ∈ S.carrier := by sorry
