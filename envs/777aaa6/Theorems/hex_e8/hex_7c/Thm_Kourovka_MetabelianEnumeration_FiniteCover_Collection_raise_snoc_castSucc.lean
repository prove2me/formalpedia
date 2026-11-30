-- Prove2me | Theorems.hex_e8.hex_7c.Thm_Kourovka_MetabelianEnumeration_FiniteCover_Collection_raise_snoc_castSucc
-- name    : Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T07:44:05.272088+00:00
-- url     : https://prove2.me/theorems/e87c1b9d-f3a9-40c7-9503-33be6357f64c
-- title:
--   Collection: raise snoc cast Succ
-- statement:
--   The Collection construction uses the raise snoc cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Collection/Collection.lean#L98-L100
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Collection/Collection.lean#L98-L100

import Definitions.hex_d1.hex_e0.Def_Kourovka_Covers_FiniteCover
import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Subgroup.Centralizer
import Definitions.hex_6a.hex_b3.Def_Kourovka_Collection_Collection
set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.FiniteCover Kourovka.MetabelianEnumeration.FiniteCover.Collection
variable {G : Type*} [Group G]

theorem Kourovka.MetabelianEnumeration.FiniteCover.Collection.raise_snoc_castSucc {k : ℕ} (v : Lattice k) (m : ℤ) (i : Fin k) :
    raise (Fin.snoc v m) i.castSucc = Fin.snoc (raise v i) m := by sorry
