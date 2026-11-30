-- Prove2me | Theorems.hex_e9.hex_58.Thm_GlobalTheory_ChartDensity_chart_squeeze
-- name    : GlobalTheory.ChartDensity.chart_squeeze
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:44:15.296483+00:00
-- url     : https://prove2.me/theorems/e958c4c1-24f1-5f3f-abdb-7e818d1b4e1d
-- title:
--   Chart Density: chart squeeze
-- statement:
--   The Chart Density construction uses the chart squeeze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L315-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DensityInChart.lean#L315-L359

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ChartDensity.chart_squeeze {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set A) (J : V →L[ℝ] A) (P : A →L[ℝ] V) (hP : ∀ x, P (J x) = x)
    (Λ : A → V) (hΛ : HasStrictFDerivAt Λ P 1) (hl : ∀ᶠ x in 𝓝 (0 : V), Λ (NormedSpace.exp (J x)) = x)
    (hr : ∀ᶠ g in 𝓝 (1 : A), g ∈ S → NormedSpace.exp (J (Λ g)) = g)
    (Φ : E → A) (L : E ≃L[ℝ] V) (hΦ0 : Φ 0 = 1) (hΦS : ∀ᶠ x in 𝓝 (0 : E), Φ x ∈ S)
    (hΦ : HasStrictFDerivAt Φ (J.comp (L : E →L[ℝ] V)) 0) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (fun x => NormedSpace.exp (J x)) '' (L '' Metric.ball 0 ((1 - ε) * r)) ⊆ Φ '' Metric.ball 0 r ∧
      Φ '' Metric.ball 0 r ⊆ (fun x => NormedSpace.exp (J x)) '' (L '' Metric.ball 0 ((1 + ε) * r)) := by sorry
