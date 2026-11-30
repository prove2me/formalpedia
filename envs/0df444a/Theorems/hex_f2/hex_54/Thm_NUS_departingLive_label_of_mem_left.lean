-- Prove2me | Theorems.hex_f2.hex_54.Thm_NUS_departingLive_label_of_mem_left
-- name    : NUS.departingLive_label_of_mem_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:22:34.539577+00:00
-- url     : https://prove2.me/theorems/f2543c6a-7e41-48f4-b836-87b578f69fc4
-- title:
--   NUS: departing Live label of mem left
-- statement:
--   Symmetric immediate cancellation leaves coefficient one at the label.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L283-L290
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L283-L290

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departingLive_label_of_mem_left {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hij : i ≠ j) (hcard : ν.card ≤ 2)
    (hmem : i ∈ ν) (hne : ν ≠ {i, j}) : departingLive i j ν j = 1 := by sorry
