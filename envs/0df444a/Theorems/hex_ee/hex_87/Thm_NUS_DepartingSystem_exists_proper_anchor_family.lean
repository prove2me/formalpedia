-- Prove2me | Theorems.hex_ee.hex_87.Thm_NUS_DepartingSystem_exists_proper_anchor_family
-- name    : NUS.DepartingSystem.exists_proper_anchor_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:26.137051+00:00
-- url     : https://prove2.me/theorems/ee871062-51d4-5f7a-8191-e4e4c47a0cec
-- title:
--   Departing System: exists proper anchor family
-- statement:
--   Choosing one proper label for every distinct type produces the proper-anchor
--   configuration family used by the common-cut lemma.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1953-L2016
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1953-L2016

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.exists_proper_anchor_family {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {V : Type*}
    [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) :
    ∃ F : Finset (Configuration V),
      F.card = (D.properTypes i).card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        ∃ j : OtherLabel i, j ∈ D.properLabels i ∧ j.1 ∈ T ∧
          ∃ u ∈ T, u ∈ D.liveType (anchorPair i j) := by sorry
