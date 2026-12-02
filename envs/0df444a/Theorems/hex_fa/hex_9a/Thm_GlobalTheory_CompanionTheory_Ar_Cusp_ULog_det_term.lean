-- Prove2me | Theorems.hex_fa.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ULog_det_term
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.ULog.det_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:16:30.992429+00:00
-- url     : https://prove2.me/theorems/fa9aaf93-f072-5103-9874-67f5e76420f9
-- title:
--   ULog: det term
-- statement:
--   The ULog construction uses the det term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormLowerBoundNearCusp.lean#L348-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RiemannFormLowerBoundNearCusp.lean#L348-L381

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog

theorem GlobalTheory.CompanionTheory.Ar.Cusp.ULog.det_term {n a g m : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
    (F : (Fin n → ℂ) → Matrix (Fin m) (Fin g) ℂ) (hF : ContinuousAt F 0) (hr : (F 0).rank = m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), (∀ i : Fin n, i.val < a → z i ≠ 0) →
      (L.H z).IsHermitian →
      |Real.log (F z * L.H z * (F z)ᴴ).det.re| ≤ C * (1 + Real.log (Flat.logSize a z)) := by sorry
