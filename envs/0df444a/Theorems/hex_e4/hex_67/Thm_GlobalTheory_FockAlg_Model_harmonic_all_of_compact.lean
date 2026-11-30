-- Prove2me | Theorems.hex_e4.hex_67.Thm_GlobalTheory_FockAlg_Model_harmonic_all_of_compact
-- name    : GlobalTheory.FockAlg.Model.harmonic_all_of_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:43.289457+00:00
-- url     : https://prove2.me/theorems/e4675b82-5d6d-5b73-8a2b-7deecae8c0e0
-- title:
--   Model: harmonic all of compact
-- statement:
--   The Model construction uses the harmonic all of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L50-L59

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial

theorem GlobalTheory.FockAlg.Model.harmonic_all_of_compact (p q r : ℕ) : harm1 p q r 0 = Set.univ := by sorry
