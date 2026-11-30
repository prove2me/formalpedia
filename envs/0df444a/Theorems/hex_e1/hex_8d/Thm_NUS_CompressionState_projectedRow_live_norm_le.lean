-- Prove2me | Theorems.hex_e1.hex_8d.Thm_NUS_CompressionState_projectedRow_live_norm_le
-- name    : NUS.CompressionState.projectedRow_live_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:00.197302+00:00
-- url     : https://prove2.me/theorems/e18d7d50-897f-4755-8230-02951bf8c13c
-- title:
--   Compression State: projected Row live norm le
-- statement:
--   Every collision row has live `ℓ1`-norm at most four.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L676-L701
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L676-L701

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.CompressionState
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.CompressionState.projectedRow_live_norm_le (st : CompressionState S P C V)
    (t : Sym2 (Fin n)) :
    ∑ v : V, |st.projectedRow t (Sum.inr v)| ≤ 4 := by sorry
