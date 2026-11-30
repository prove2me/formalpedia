-- Prove2me | Theorems.hex_ea.hex_de.Thm_PositivityTheory_Rg_Sw_AbsSt_detU1
-- name    : PositivityTheory.Rg.Sw.AbsSt.detU1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:17:46.809145+00:00
-- url     : https://prove2.me/theorems/eade0d87-c977-56f8-bac2-45acd7d9d346
-- title:
--   Abs St: det U1
-- statement:
--   The Abs St construction uses the det U1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RowsBlocks.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RowsBlocks.lean#L15-L21

import Mathlib
import Definitions.hex_79.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_InGBlocks
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw IwaPf
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.detU1 : CayleyBlocksInvertible := by sorry
