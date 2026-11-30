-- Prove2me | Theorems.hex_de.hex_03.Thm_PermanentRollout_sourceRowBlock_biUnion_erase
-- name    : PermanentRollout.sourceRowBlock_biUnion_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/de0319fc-e70a-474b-9576-11afae160de3
-- title:
--   PermanentRollout.sourceRowBlock_biUnion_erase
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators

theorem PermanentRollout.sourceRowBlock_biUnion_erase (b t : ℕ) (h : Fin b) :
    ((Finset.univ : Finset (Fin b)).erase h).biUnion
        (sourceRowBlock b t) =
      (Finset.univ : Finset (Fin (b * t))) \ sourceRowBlock b t h := by sorry
