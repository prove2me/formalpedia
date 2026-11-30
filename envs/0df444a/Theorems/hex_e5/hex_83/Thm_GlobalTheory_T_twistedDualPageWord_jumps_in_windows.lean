-- Prove2me | Theorems.hex_e5.hex_83.Thm_GlobalTheory_T_twistedDualPageWord_jumps_in_windows
-- name    : GlobalTheory.T.twistedDualPageWord_jumps_in_windows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:55:08.237143+00:00
-- url     : https://prove2.me/theorems/e583d1cb-bc62-5118-a945-b91f04b9f4dd
-- title:
--   T: twisted Dual Page Word jumps in windows
-- statement:
--   The T construction uses the twisted Dual Page Word jumps in windows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordJumpsInWindowsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualPageWordJumpsInWindowsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordJumpsInWindows
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_91.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordJumpsInWindowsStatement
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

theorem GlobalTheory.T.twistedDualPageWord_jumps_in_windows : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → (pageWord L j ε τ φ).T1 ∧ ∀ i, ∀ u ∈ (pageWord L j ε τ φ).J1 i, -((pageWord L j ε τ φ).Mi i : ℤ) ≤ u ∧ u ≤ (pageWord L j ε τ φ).hi i := by sorry
