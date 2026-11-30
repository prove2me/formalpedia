-- Prove2me | Theorems.hex_dd.hex_cf.Thm_NUS_DepartingSystem_exists_large_anchor_family
-- name    : NUS.DepartingSystem.exists_large_anchor_family
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:14.686802+00:00
-- url     : https://prove2.me/theorems/ddcf2c27-fba5-5a7b-8469-0885d9efe627
-- title:
--   Departing System: exists large anchor family
-- statement:
--   Either large easy-label set or many proper types supplies a common-cut family of
--   density `1/8`; every hit of that family covers the anchor after promotion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2027-L2059
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2027-L2059

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.exists_large_anchor_family {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {V : Type*}
    [Fintype V] [DecidableEq V] {B : LiveBlocks n V}
    (D : DepartingSystem P B) (i : V) (hm : 16 ≤ Fintype.card V)
    (hlarge : Fintype.card V ≤ 8 * (D.easyLabels i).card ∨
      Fintype.card V ≤ 8 * (D.properTypes i).card) :
    ∃ F : Finset (Configuration V),
      (1 / 8 : ℝ) * Fintype.card V ≤ F.card ∧
      Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
      Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
      ∀ (T : Finset V) (c : Configuration V), c ∈ F → Hits T c →
        D.SampleCoversAnchor i T := by sorry
