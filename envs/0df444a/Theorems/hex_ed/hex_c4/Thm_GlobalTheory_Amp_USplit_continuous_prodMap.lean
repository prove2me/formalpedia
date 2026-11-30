-- Prove2me | Theorems.hex_ed.hex_c4.Thm_GlobalTheory_Amp_USplit_continuous_prodMap
-- name    : GlobalTheory.Amp.USplit.continuous_prodMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:32:03.592039+00:00
-- url     : https://prove2.me/theorems/edc446c0-fa06-5b60-a5b9-087093239959
-- title:
--   USplit: continuous prod Map
-- statement:
--   The USplit construction uses the continuous prod Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousUpperOff.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousUpperOff.lean#L111-L116

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.USplit

theorem GlobalTheory.Amp.USplit.continuous_prodMap {r : ℕ} (β : Fin r → ℕ) : Continuous (prodMap β) := by sorry
