-- Prove2me | Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live
-- name    : NUS.CompressionState.projectedRow_live
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:17:57.074634+00:00
-- url     : https://prove2.me/theorems/f2606391-8182-48fe-8f3a-e86eb6397a26
-- title:
--   Compression State: projected Row live
-- statement:
--   The Compression State construction uses the projected Row live property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L703-L716
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L703-L716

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

theorem NUS.CompressionState.projectedRow_live (st : CompressionState S P C V) {i j : V}
    (_hij : i ≠ j) {t : Sym2 (Fin n)}
    (ht : t ∈ MinimalNUS.rectangle (st.blocks.block i) (st.blocks.block j)) :
    (fun v => st.projectedRow t (Sum.inr v)) =
      departingLive i j (liveLabels st.blocks (P.μ t)) := by sorry
