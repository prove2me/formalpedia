-- Prove2me | Theorems.hex_e1.hex_52.Thm_NUS_MinimalNUS_finrank_span_rhoQ
-- name    : NUS.MinimalNUS.finrank_span_rhoQ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:05:40.929527+00:00
-- url     : https://prove2.me/theorems/e152c23f-0934-4d1a-84fb-30bffd4bfa8a
-- title:
--   Minimal NUS: finrank span rho Q
-- statement:
--   **Lemma 1.3, first part.**  The collision lattice has rational rank `n − 1`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L286-L324
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L286-L324

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.finrank_span_rhoQ (P : S.Pairing) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (S.rhoQ P))) = n - 1 := by sorry
