-- Prove2me | Theorems.hex_e5.hex_f3.Thm_DynStrings_Supplement_fusion_search_tree_lookup
-- name    : DynStrings.Supplement.fusion_search_tree_lookup
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-04T08:39:28.090481+00:00
-- url     : https://prove2.me/theorems/e5f3d312-b3b2-5fab-9344-25ea10707674
-- title:
--   Exact Word-RAM lookup in a balanced heap fusion tree
-- statement:
--   A uniform Word-RAM loop loads the current descriptor, uses packed strict rank to choose the child, follows its stored pointer and eventually checks the full key at the leaf. The proof gives a step bound of 179 + 242 times the integer logarithm of the live entry count to the minimum fanout, and preserves heap, allocation frontier and coin cursor. The hypothesis describes the existing balanced heap representation.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_07.hex_ff.Def_DynStrings_Supplement_FusionSearchTree

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem DynStrings.Supplement.fusion_search_tree_lookup {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper x : ℕ) (rows : List (ℕ × Val w))
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hUpper : x ≤ upper) (hb : 1 < b)
    (hTree : FusionTreeRep m b entry height upper rows)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) :
    let out := run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * Nat.log b (max 1 rows.length))
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      FusionTreeAnswer rows x out.mem := by
  sorry
