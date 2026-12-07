-- Prove2me | Theorems.hex_ec.hex_e8.Thm_PositivityTheory_Rg_Sw_Glob_VacB_inG_nbar
-- name    : PositivityTheory.Rg.Sw.Glob.VacB.inG_nbar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:20.288041+00:00
-- url     : https://prove2.me/theorems/ece804aa-b23a-584e-84a2-dcd2453f2711
-- title:
--   Vac B: in G nbar
-- statement:
--   The Vac B construction uses the in G nbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfInG.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DetNeOfInG.lean#L38-L39

import Definitions.hex_43.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussSt
import Definitions.hex_b1.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfInG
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.VacB.inG_nbar (c : Matrix (Fin n) (Fin n) ℂ) (hc : cᴴ = c) : InG (nbar c) := by sorry
