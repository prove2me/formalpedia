-- Prove2me | Theorems.hex_b0.hex_07.Thm_TwoTreeClosure_filter_depthNodes_letter
-- name    : TwoTreeClosure.filter_depthNodes_letter
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:25:27.86501+00:00
-- url     : https://prove2.me/theorems/b0076cdf-a611-4a52-9c98-7890f31fd3ce
-- title:
--   The depth-`(h+1)` nodes with ascent letter `l` are exactly the nodes reached by a
-- statement:
--   The depth-`(h+1)` nodes with ascent letter `l` are exactly the nodes reached by a
--   length-`h` word followed by `l`.
--
--   ```lean
--   theorem TwoTreeClosure.filter_depthNodes_letter(h : ℕ) (l : Letter) :
--       (depthNodes (h + 1)).filter (fun p => letterOf p.1 p.2 = l)
--         = (words h).image (fun w => follow (w ++ [l]) (2, 1)) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Bridges/TwoTreeClosure/SearchLowerBound.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Bridges/TwoTreeClosure/SearchLowerBound.lean#L151

-- Thm stub generated from Bridges/TwoTreeClosure/SearchLowerBound.lean
import Mathlib
import Definitions.hex_c7.hex_a5.Def_Bridges_TwoTreeClosure_AscentEconomics
import Definitions.hex_1b.hex_a3.Def_Bridges_TwoTreeClosure_AscentWord
import Definitions.hex_1f.hex_ea.Def_Bridges_TwoTreeClosure_SearchLowerBound
import Definitions.hex_cd.hex_8b.Def_Bridges_TwoTreeClosure_TreeCore

/-!
# Search lower bounds and exact letter counts on the Berggren/Price tree

Third cycle of the two-tree programme.  `TreeCore` shows that no cheap probe reads
the ascent letter from `N`; `AscentWord` shows that the letters *are* a normal form.
This file quantifies what a searcher who cannot read the letters must pay, and how
much letter information the tree measure itself carries.

* `words h` enumerates the `{A,B,C}`-words of length `h`; `card_words` : there are
  exactly `3 ^ h` of them and `mem_words_iff` characterises membership by length.
* `depthNodes h` is the set of nodes at depth `h` below the root; `card_depthNodes`
  gives it exactly `3 ^ h` elements (an ascent-word refinement of `card_desc`).
* `card_depthNodes_letter` : **exact letter equidistribution over the tree measure** —
  for every letter `L`, exactly `3 ^ h` of the `3 ^ (h+1)` nodes at depth `h + 1`
  carry the letter `L`.  So a *uniform* node at depth `h+1` carries a full
  `log₂ 3` bits of last-letter entropy, while the blindness theorems of `TreeCore`
  say that none of it is readable from the hypotenuse.
* `exists_unvisited_node`, `majority_unvisited` : the adversary/pigeonhole lower
  bound.  A blind searcher who visits fewer than `3 ^ h` nodes misses some depth-`h`
  node, and one who visits fewer than `3 ^ h / 2` misses a strict majority of them.
* `restart_beats_exhaustive_half`, `guided_beats_exhaustive_of_gt_third`,
  `exhaustive_beats_guided_of_lt_third` : the accuracy threshold at which the
  restarted guided ascent overtakes exhaustive search is exactly `1/3` — the
  reciprocal of the branching base pinned by `card_desc`.  This is the *cost* side of
  the closure, complementing the *budget* side `0.85 < α* ≤ 0.86` of
  `AscentEconomics`.
-/

open TwoTreeClosure

open Finset Filter


/-! ### Counting words -/





/-! ### Counting nodes at a fixed depth -/

theorem TwoTreeClosure.filter_depthNodes_letter(h : ℕ) (l : Letter) :
    (depthNodes (h + 1)).filter (fun p => letterOf p.1 p.2 = l)
      = (words h).image (fun w => follow (w ++ [l]) (2, 1)) := by sorry
