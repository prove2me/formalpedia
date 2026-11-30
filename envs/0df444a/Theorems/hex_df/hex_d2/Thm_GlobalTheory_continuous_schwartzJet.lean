-- Prove2me | Theorems.hex_df.hex_d2.Thm_GlobalTheory_continuous_schwartzJet
-- name    : GlobalTheory.continuous_schwartzJet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:55.210934+00:00
-- url     : https://prove2.me/theorems/dfd2941a-ecaa-4a70-8f25-648553769a06
-- title:
--   Global Theory: continuous schwartz Jet
-- statement:
--   The Global Theory construction uses the continuous schwartz Jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyPairingIntegralCommute.lean#L69-L76

import Mathlib
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.continuous_schwartzJet (K N : ℕ) : Continuous (schwartzJet (V := V) K N) := by sorry
