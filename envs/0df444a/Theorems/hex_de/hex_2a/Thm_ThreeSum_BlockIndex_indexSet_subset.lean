-- Prove2me | Theorems.hex_de.hex_2a.Thm_ThreeSum_BlockIndex_indexSet_subset
-- name    : ThreeSum.BlockIndex.indexSet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:28:08.675319+00:00
-- url     : https://prove2.me/theorems/de2a9047-175a-4cf3-9de0-e7c1ea98edd1
-- title:
--   Block Index: index Set subset
-- statement:
--   The Block Index construction uses the index Set subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockIndex.lean#L55-L57
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BlockIndex.lean#L55-L57

import Definitions.hex_81.hex_7d.Def_Submission_ThreeSum_OneHotMask
import Definitions.hex_6f.hex_41.Def_Submission_ThreeSum_BlockEncoding
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_8b.hex_80.Def_Submission_ThreeSum_BlockIndex
set_option autoImplicit false
open ThreeSum ThreeSum.BlockIndex
open Finset BlockRows BlockEncoding GlobalEncoding LocalHashMoments LocalCoverBounds
open scoped BigOperators
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem ThreeSum.BlockIndex.indexSet_subset {J L : ℕ} (S T : Finset (Coord J L)) :
    indexSet S ⊆ indexSet T ↔ S ⊆ T := by sorry
