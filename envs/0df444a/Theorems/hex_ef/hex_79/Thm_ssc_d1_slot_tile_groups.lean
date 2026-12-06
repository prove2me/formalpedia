-- Prove2me | Theorems.hex_ef.hex_79.Thm_ssc_d1_slot_tile_groups
-- name    : ssc_d1_slot_tile_groups
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:13.901585+00:00
-- url     : https://prove2.me/theorems/ef79133f-8a27-5a05-be2a-81d0efb2d25f
-- title:
--   Packet symbols and crossing tile bits
-- statement:
--   Reading the selected slot bit from the numeric address gives the orientation produced by the packing map. In the same packet a row crossing to a tile has the tile's grouping bit and its target symbol.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, modes for interactions between groups. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_79.hex_68.Def_SscTiles

theorem ssc_d1_slot_tile_groups {K : Type} {n a r : ℕ} (place : Fin n → K × Fin (2^a)) (symbols : K → Fin r × Fin r)
    (i : Fin a) (e : Fin n) :
    let t := Ssc.D1.tileAt place i.val e
    let s := symbols (place e).1
    let groups := Ssc.D1.tileGroups symbols t
    (Ssc.D1.slotDigits (place e).2 i = (place e).2.val.testBit i.val) ∧
    groups = (if Ssc.D1.slotDigits (place e).2 i then (max s.1 s.2,min s.1 s.2)
      else (min s.1 s.2,max s.1 s.2)) ∧
    ∀ tile : Ssc.D1.Tile K i.val, (place e).1=tile.1 → groups.1 ≠ (Ssc.D1.tileGroups symbols tile).2 →
      (place e).2.val.testBit i.val=tile.2.val.testBit i.val ∧ groups.1=(Ssc.D1.tileGroups symbols tile).1 := by sorry
