-- Prove2me | Theorems.hex_ee.hex_14.Thm_GlobalTheory_Tube_thin_tube
-- name    : GlobalTheory.Tube.thin_tube
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:34:37.01455+00:00
-- url     : https://prove2.me/theorems/ee14f3e7-da6a-5acd-bb2e-766eaceaf44c
-- title:
--   Tube: thin tube
-- statement:
--   The Tube construction uses the thin tube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarVolumeThinTubeUnitaryProductAsymptotic.lean#L30-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarVolumeThinTubeUnitaryProductAsymptotic.lean#L30-L69

import Mathlib
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_f7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLieEUnitaryGroupIffOfInvolutiveStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProductChartTangentEquivBallVolumeStatement
import Definitions.hex_38.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntryStatement
import Definitions.hex_7b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArcStatement
import Definitions.hex_01.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThinUnitaryTubeVolumeLimitArithStatement
import Definitions.hex_20.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarVolumeThinTubeUnitaryProductAsymptotic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Tube

theorem GlobalTheory.Tube.thin_tube : ∀ (k : ℕ) (η : ℝ), 1 ≤ k → (η = 1 ∨ η = -1) → ∀ (μ : Measure (PI.MtM (k + 1))) (μ₀ : Measure (PI.MtM k)) (c c₀ : ℝ), 0 < c → 0 < c₀ → PI.IsHaarOnM (UH (Matrix.diagonal fun j : Fin (k + 1) => if j = Fin.last k then (η : ℂ) else 1)) μ → HasDens (UH (Matrix.diagonal fun j : Fin (k + 1) => if j = Fin.last k then (η : ℂ) else 1)) μ (ENNReal.ofReal c) → PI.IsHaarOnM (UH (1 : Matrix (Fin k) (Fin k) ℂ)) μ₀ → μ₀ Set.univ = 1 → HasDens (UH (1 : Matrix (Fin k) (Fin k) ℂ)) μ₀ (ENNReal.ofReal c₀) → Tendsto (fun t : ℝ => μ {g | |‖g (Fin.last k) (Fin.last k)‖ ^ 2 - 1| ≤ t} / ENNReal.ofReal (t ^ k)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (c / c₀ * (2 * Real.pi) ^ (k + 1) / (k.factorial : ℝ)))) := by sorry
