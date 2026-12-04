-- Prove2me | Theorems.hex_ec.hex_15.Thm_DynStrings_Supplement_fusion_owned_insertion_with_room
-- name    : DynStrings.Supplement.fusion_owned_insertion_with_room
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T13:29:09.003041+00:00
-- url     : https://prove2.me/theorems/ec15557b-70cb-53c6-bf20-8b5169f2f81f
-- title:
--   Insert into a balanced fusion tree when the routed leaf has room
-- statement:
--   Starting with a certified owned fusion tree and a fresh full key whose leaf has room, the executable Word-RAM insertion takes at most 1163 plus 242 times the height instructions. It inserts the key with its payload, preserves height and total space, keeps all blocks outside the owned tree unchanged, and restores the writable tree certificate with the same footprint.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_51.hex_2f.Def_DynStrings_Supplement_FusionOwnedInsertion

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_owned_insertion_with_room {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper x : ℕ) (rows : List (ℕ × Val w)) (footprint : Finset ℕ)
    (value : Val w) (tree : FusionOwnedTree m b entry height upper rows footprint)
    (hw : 5 ≤ w) (hx : x ≤ upper) (hFresh : x ∉ rows.map Prod.fst)
    (hRoom : ∀ target bound leafRows blocks
      (leaf : WritableFusionLeaf m target blocks bound leafRows),
      FusionEditPath m b x blocks.writes target bound leafRows entry height upper rows →
      leafRows.length < leaf.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionTreeAtRoom ω ⟨0, m, .running⟩ (1163 + 242 * height)
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame footprint m out.mem ∧
      ∃ newRows, FusionOwnedTree out.mem b entry height upper newRows footprint ∧
        ∀ item, item ∈ newRows ↔ item = (x, value) ∨ item ∈ rows := by
  sorry
