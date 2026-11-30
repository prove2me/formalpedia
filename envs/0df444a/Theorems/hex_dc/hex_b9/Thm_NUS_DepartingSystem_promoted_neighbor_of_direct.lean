-- Prove2me | Theorems.hex_dc.hex_b9.Thm_NUS_DepartingSystem_promoted_neighbor_of_direct
-- name    : NUS.DepartingSystem.promoted_neighbor_of_direct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:36.827387+00:00
-- url     : https://prove2.me/theorems/dcb99503-5355-4658-b1d0-d440ce575742
-- title:
--   Departing System: promoted neighbor of direct
-- statement:
--   The Departing System construction uses the promoted neighbor of direct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2341-L2355
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2341-L2355

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.promoted_neighbor_of_direct {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.2 ∈ D.liveType e) (T : Finset V) (hiT : e.1.1 ∉ T) :
    ∃ y, ((st.promote T).unitGraph (8 * M)).Adj (some ⟨e.1.1, hiT⟩) y := by sorry
