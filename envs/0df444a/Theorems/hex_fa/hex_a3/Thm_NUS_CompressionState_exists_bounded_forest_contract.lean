-- Prove2me | Theorems.hex_fa.hex_a3.Thm_NUS_CompressionState_exists_bounded_forest_contract
-- name    : NUS.CompressionState.exists_bounded_forest_contract
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:30.753118+00:00
-- url     : https://prove2.me/theorems/faa3087c-c43f-402d-a99a-dea2a01f7a0d
-- title:
--   Compression State: exists bounded forest contract
-- statement:
--   A quantitative one-shot interface to forest contraction.  Once all but `f` live
--   vertices have a unit-graph neighbour, it returns an explicit next compression state
--   with the paper's retained-vertex and coefficient bounds.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3611-L3627
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3611-L3627

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_bounded_forest_contract {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M R : ℤ} (hM : st.CoreBound M)
    (hR : 0 ≤ R) (f : ℕ)
    (hf : (st.isolatedLive R).card ≤ f) :
    ∃ plan : ForestPivotPlan st R,
      2 * Fintype.card plan.Roots ≤ Fintype.card V + f ∧
      plan.contract.CoreBound (M + 3 * R) := by sorry
