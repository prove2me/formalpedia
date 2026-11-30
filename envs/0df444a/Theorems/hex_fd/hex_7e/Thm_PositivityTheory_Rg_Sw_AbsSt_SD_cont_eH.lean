-- Prove2me | Theorems.hex_fd.hex_7e.Thm_PositivityTheory_Rg_Sw_AbsSt_SD_cont_eH
-- name    : PositivityTheory.Rg.Sw.AbsSt.SD.cont_eH
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:06.104134+00:00
-- url     : https://prove2.me/theorems/fd7ea925-2232-5bc2-bdcd-2b54042b5f64
-- title:
--   SD: cont e H
-- statement:
--   The SD construction uses the cont e H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerT.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerT.lean#L71-L72

import Mathlib
import Definitions.hex_94.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerF
import Definitions.hex_83.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.SD
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem PositivityTheory.Rg.Sw.AbsSt.SD.cont_eH (H : Matrix (Fin n) (Fin n) ℂ) : Continuous (eH H) := by sorry
