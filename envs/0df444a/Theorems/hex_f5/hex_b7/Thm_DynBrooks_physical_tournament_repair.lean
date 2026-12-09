-- Prove2me | Theorems.hex_f5.hex_b7.Thm_DynBrooks_physical_tournament_repair
-- name    : DynBrooks.physical_tournament_repair
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:17:38.306691+00:00
-- url     : https://prove2.me/theorems/f5b7fd7d-dff7-5776-afa8-2490693dc516
-- title:
--   A 29-instruction word-RAM loop implements the complete minimum repair path
-- statement:
--   A physical RAM holds full-width unsigned keys and bitwise-complemented subtree minima in disjoint fixed-stride lanes. Starting at row $i$, a finite program recomputes all cached words along the path $i,\lfloor i/2\rfloor,\ldots,1$ and exits with index zero. If the population and lanes fit their specified signed and unsigned addresses, the final words agree exactly with the mathematical minimum-cache repair. For $p(i)$ the number of visited rows and initial nonzero population $S$, the exact time and guaranteed peak space are $$t=29p(i)+2,\qquad S_{\rm peak}\le S+t.$$ Every other cell outside seven even temporary registers is preserved. No input, output or random word is consumed, and no instruction before exit leaves the linked block. The number of visits is logarithmic in the occupied population independently of word width.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original physical implementation of the minimum-maintenance primitive used for insertion and swap-delete in the sparse-bank lowering.

import Definitions.hex_f3.hex_db.Def_DynBrooks_TournamentRepairRAM

namespace DynBrooks

theorem physical_tournament_repair : TournamentRepairRAMSpec := by sorry

end DynBrooks
