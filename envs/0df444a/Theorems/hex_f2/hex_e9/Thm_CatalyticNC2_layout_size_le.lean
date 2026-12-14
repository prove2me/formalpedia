-- Prove2me | Theorems.hex_f2.hex_e9.Thm_CatalyticNC2_layout_size_le
-- name    : CatalyticNC2.layout_size_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:38:05.851934+00:00
-- url     : https://prove2.me/theorems/f2e90d92-7d03-5211-aca9-fab7ca7662c8
-- title:
--   The layout fits in $(L+1)\,n^{k}\,2^{kb}$ cells
-- statement:
--   There is a constant $k$ such that for every layout with $G$ gates, slab depth $b$ and $L$ slabs, and every $n\ge 2$ with $G\le n$, the number of cells of the layout is at most
--   $$(L+1)\,n^{k}\,2^{kb}.$$
--
--   The layout has $(L+1)G$ buffer cells and $L\,b\,G$ blocks of $2^{256b+128}$ cells. This is the catalytic-space bound $C=(L+1)\,n^{O(1)}2^{O(b)}$ of the main tradeoff theorem.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1 (catalytic bits $C$), and p. 8, "Resources and uniformity"

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout

namespace CatalyticNC2

theorem layout_size_le :
    ∃ k : ℕ, ∀ (ly : Layout) (n : ℕ), 2 ≤ n → ly.G ≤ n →
      ly.size ≤ (ly.L + 1) * n ^ k * 2 ^ (k * ly.b) := by sorry

end CatalyticNC2
