-- Prove2me | Theorems.hex_de.hex_44.Thm_GlobalTheory_T_unitaryRealTraceBump_peak_properties
-- name    : GlobalTheory.T.unitaryRealTraceBump_peak_properties
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:57:03.718673+00:00
-- url     : https://prove2.me/theorems/de4452ce-a176-529a-b475-9ce652958c70
-- title:
--   T: unitary Real Trace Bump peak properties
-- statement:
--   The T construction uses the unitary Real Trace Bump peak properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPeakPropertiesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPeakPropertiesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPeakProperties
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPeakPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryRealTraceBump_peak_properties : ∀ n : ℕ, 0 < n → Continuous (GlobalTheory.KFinAvg.peak n) ∧ GlobalTheory.KFinAvg.peak n 1 = 1 ∧ (∀ g ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)), 0 ≤ GlobalTheory.KFinAvg.peak n g ∧ GlobalTheory.KFinAvg.peak n g ≤ 1) ∧ ∀ U ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), ∃ δ < 1, ∀ g ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)), g ∉ U → GlobalTheory.KFinAvg.peak n g ≤ δ := by sorry
