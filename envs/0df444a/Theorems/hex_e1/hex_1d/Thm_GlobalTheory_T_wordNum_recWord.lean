-- Prove2me | Theorems.hex_e1.hex_1d.Thm_GlobalTheory_T_wordNum_recWord
-- name    : GlobalTheory.T.wordNum_recWord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:08:17.687571+00:00
-- url     : https://prove2.me/theorems/e11dd77a-0bbd-4234-b9df-a431e4965f25
-- title:
--   T: word Num rec Word
-- statement:
--   The T construction uses the word Num rec Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordParametersNumbersStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordParametersNumbersStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordParams
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordParametersNumbersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.wordNum_recWord : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) {n : ℕ} (g : ZMod n → D.R.GG) (ψ : D.R.GG), Roomy L C → IsOrbit g ψ → WordNum L (recWord L j ε g) := by sorry
