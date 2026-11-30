-- Prove2me | Theorems.hex_ea.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_add_le_mul_pow_of_sq_le_of_le_mul
-- name    : GlobalTheory.CompanionTheory.SW.Core.ThetaBound.add_le_mul_pow_of_sq_le_of_le_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:27.389539+00:00
-- url     : https://prove2.me/theorems/eaf75104-812d-5da8-9a5b-ab9dab2e699a
-- title:
--   Theta Bound: add le mul pow of sq le of le mul
-- statement:
--   The Theta Bound construction uses the add le mul pow of sq le of le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L179-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ThetaAverageExpectedCount.lean#L179-L192

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SW.Core.ThetaBound.add_le_mul_pow_of_sq_le_of_le_mul {w T κ C₀ C' : ℝ} {n : ℕ} (hT : 0 < T) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) (hw0 : 0 ≤ w)
    (hw : w ≤ Real.sqrt (T / κ) ^ n) :
    w * (C₀ * (C' * (Real.sqrt T ^ n)⁻¹)) ≤ C₀ * |C'| * Real.sqrt κ⁻¹ ^ n := by sorry
