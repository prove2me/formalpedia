-- Prove2me | Theorems.hex_e9.hex_0d.Thm_DynApproxIdx_Main_RangeTree_build_catalogs
-- name    : DynApproxIdx.Main.RangeTree.build_catalogs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:19.046301+00:00
-- url     : https://prove2.me/theorems/e90d4bf0-d3a4-5f25-8783-881886a6e40b
-- title:
--   Build all secondary catalogs of a planar range tree on the word RAM
-- statement:
--   For a list of $n$ points with payloads and identifiers given by their input positions, a single preprocessing fragment builds the fixed range-tree memory representation with all identifiers live. It reads the prescribed input words and stops at the common operation entry within
--   $$B(n+1)\log_2(n+2)$$
--   steps. This holds for every choice of linked update and query fragments, every coin tape, and every width at least a constant times $\lceil\log_2(\sigma+3)\rceil$, where $\sigma$ bounds the input words.
--
--   The representation includes x-ranks, the y-sorted catalogs of aligned x-rank blocks, inverse slot indices, live successor links, and secondary occupancy summaries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf Component of the balanced two-level range-tree construction, specialized to a dyadic primary tree and threaded secondary catalogs.

import Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM

namespace DynApproxIdx.Main.RangeTree
open DynBrooks

theorem build_catalogs :
    ∃ (build : Program) (B : ℝ) (u : ℕ), 0 ≤ B ∧
    ∀ (erase query : Program) (pts : Points) (σ w : ℕ),
      BoundedWords (pointWords pts) σ → u * Nat.clog 2 (σ + 3) ≤ w →
      ∀ ω : ℕ → BitVec w,
        let P := link build erase query
        let start := initConfig w (pointWords pts)
        LeReal (time P ω start) (B * ((pts.length : ℝ) + 1) * L pts) ∧
        ∃ st, complete P ω start = some st ∧ Ready build.length st pts {i | i < pts.length} := by sorry

end DynApproxIdx.Main.RangeTree
