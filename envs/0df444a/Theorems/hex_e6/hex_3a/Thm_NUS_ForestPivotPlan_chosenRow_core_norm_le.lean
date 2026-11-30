-- Prove2me | Theorems.hex_e6.hex_3a.Thm_NUS_ForestPivotPlan_chosenRow_core_norm_le
-- name    : NUS.ForestPivotPlan.chosenRow_core_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:06.787078+00:00
-- url     : https://prove2.me/theorems/e63a0ec9-72eb-4f56-967e-3f14a65f3f3d
-- title:
--   Forest Pivot Plan: chosen Row core norm le
-- statement:
--   The Forest Pivot Plan construction uses the chosen Row core norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2816-L2820
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2816-L2820

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.chosenRow_core_norm_le (plan : ForestPivotPlan st R)
    {v : V} {y : Option V} (h : plan.parent v = some y) :
    (∑ c : C,
      |st.basis.repr (Submodule.Quotient.mk (plan.chosenRow h)) (Sum.inl c)|) ≤ R := by sorry
