-- Prove2me | Theorems.hex_fc.hex_3c.Thm_GlobalTheory_SelfDualDiagReal_eq_of_selfDual_diag
-- name    : GlobalTheory.SelfDualDiagReal.eq_of_selfDual_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:28.123408+00:00
-- url     : https://prove2.me/theorems/fc3c5476-0bc6-541f-9eb7-08c10e7c78ef
-- title:
--   Self Dual Diag Real: eq of self Dual diag
-- statement:
--   The Self Dual Diag Real construction uses the eq of self Dual diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureRealDiagonal.lean#L167-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureRealDiagonal.lean#L167-L208

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_91.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmForm
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FourierTransform Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.SelfDualDiagReal

theorem GlobalTheory.SelfDualDiagReal.eq_of_selfDual_diag : ∀ (κ : Type) [Fintype κ] (d : κ → ℝ), (∀ k, d k ≠ 0) →
    ∀ μ : Measure (κ → ℝ), SelfDual μ (fun x y => Complex.exp
      (2 * Real.pi * Complex.I * ((∑ k, d k * (x k * y k) : ℝ) : ℂ))) →
      μ = ENNReal.ofReal (∏ k, √|d k|) • (volume : Measure (κ → ℝ)) := by sorry
