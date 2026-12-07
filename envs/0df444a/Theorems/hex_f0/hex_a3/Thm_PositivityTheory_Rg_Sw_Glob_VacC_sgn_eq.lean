-- Prove2me | Theorems.hex_f0.hex_a3.Thm_PositivityTheory_Rg_Sw_Glob_VacC_sgn_eq
-- name    : PositivityTheory.Rg.Sw.Glob.VacC.sgn_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:31.700731+00:00
-- url     : https://prove2.me/theorems/f0a338f8-01c3-5be3-92b2-054d1e4d1b79
-- title:
--   Vac C: sgn eq
-- statement:
--   The Vac C construction uses the sgn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GramXDiag.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GramXDiag.lean#L16-L18

import Definitions.hex_b1.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfInG
import Definitions.hex_32.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussScalar
import Definitions.hex_bd.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Complex
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacC
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacS
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.VacC.sgn_eq (ε : Fin m → Bool) (a : Fin m) : sgn ε a = ((sigR ε a : ℝ) : ℂ) := by sorry
