-- Prove2me | Theorems.hex_ef.hex_b8.Thm_LateralTheory_DivDb_RepPf_mem_blk
-- name    : LateralTheory.DivDb.RepPf.mem_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:39.447329+00:00
-- url     : https://prove2.me/theorems/efb8fb9a-5ff3-5072-b90b-6d1552b43214
-- title:
--   Rep Pf: mem blk
-- statement:
--   The Rep Pf construction uses the mem blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/MinCongr.lean#L112-L115

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_a9.hex_02.Def_Development_EtaleCohomology_DivisorCycles_MinCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.RepPf
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {E : Fin n → Fin n → Mat C N}

theorem LateralTheory.DivDb.RepPf.mem_blk {i j : Fin n} : i ∈ blk E j ↔ E i j ≠ 0 := by sorry
