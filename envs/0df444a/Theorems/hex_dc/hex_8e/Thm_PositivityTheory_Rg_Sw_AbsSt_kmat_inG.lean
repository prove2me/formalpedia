-- Prove2me | Theorems.hex_dc.hex_8e.Thm_PositivityTheory_Rg_Sw_AbsSt_kmat_inG
-- name    : PositivityTheory.Rg.Sw.AbsSt.kmat_inG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:17:06.503154+00:00
-- url     : https://prove2.me/theorems/dc8eec5d-35bf-523f-b588-5a3b7c64566a
-- title:
--   Abs St: kmat in G
-- statement:
--   The Abs St construction uses the kmat in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RowsBlocks.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/RowsBlocks.lean#L46-L55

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

theorem PositivityTheory.Rg.Sw.AbsSt.kmat_inG (U1 U2 : Matrix (Fin n) (Fin n) ℂ) (h1 : U1ᴴ * U1 = 1) (h2 : U2ᴴ * U2 = 1) : InG (kmat U1 U2) := by sorry
