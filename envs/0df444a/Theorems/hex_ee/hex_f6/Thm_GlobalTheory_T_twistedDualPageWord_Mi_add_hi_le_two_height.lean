-- Prove2me | Theorems.hex_ee.hex_f6.Thm_GlobalTheory_T_twistedDualPageWord_Mi_add_hi_le_two_height
-- name    : GlobalTheory.T.twistedDualPageWord_Mi_add_hi_le_two_height
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:54:45.477128+00:00
-- url     : https://prove2.me/theorems/eef6c4a5-2f4c-5913-8b8d-674b4cec9fbb
-- title:
--   T: twisted Dual Page Word Mi add hi le two height
-- statement:
--   The T construction uses the twisted Dual Page Word Mi add hi le two height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordMiAddHiLeTwoHeightStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordMiAddHiLeTwoHeightStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordMiAddHiLeTwoHeight
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordMiAddHiLeTwoHeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedDualPageWord_Mi_add_hi_le_two_height : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → ∀ i, (((pageWord L j ε τ φ).Mi i + (pageWord L j ε τ φ).hi i : ℕ) : ℝ) ≤ 2 * hPage L := by sorry
