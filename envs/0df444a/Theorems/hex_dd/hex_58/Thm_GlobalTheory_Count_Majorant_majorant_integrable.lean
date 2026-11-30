-- Prove2me | Theorems.hex_dd.hex_58.Thm_GlobalTheory_Count_Majorant_majorant_integrable
-- name    : GlobalTheory.Count.Majorant.majorant_integrable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:47:07.847362+00:00
-- url     : https://prove2.me/theorems/dd580d8a-6055-4037-82c8-44a19a3e3ce6
-- title:
--   Majorant: majorant integrable
-- statement:
--   The Majorant construction uses the majorant integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantIntegrable.lean#L68-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantIntegrable.lean#L68-L114

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_41.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarBallGrowthUnitaryJStatement
import Definitions.hex_a6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableExpNegMulOfSublevelGrowthStatement
import Definitions.hex_8e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Majorant

theorem GlobalTheory.Count.Majorant.majorant_integrable : ∀ (n : ℕ) (ε : Fin n → Bool) (h s : ℝ), 0 ≤ h → (rkR ε = 0 ∨ 8 * Real.sqrt (rkR ε) * (s + 4 * n * rkR ε) < h) → Integrable (fun g : UJ ε => decE (rkR ε) h (dOp (uMat g)) * Real.exp (s * dOp (uMat g))) (muG ε) := by sorry
