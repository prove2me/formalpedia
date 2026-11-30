-- Prove2me | Theorems.hex_f0.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_lintegral_dens_trans_90673e070f16
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_lintegral_dens_trans_90673e070f16
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:36.378123+00:00
-- url     : https://prove2.me/theorems/f0ec6bc0-d6a9-5ac8-810e-476661be15f9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum lintegral dens trans 90673e070f16: P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum lintegral dens tr
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum lintegral dens trans 90673e070f16 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Bergman Dens Chart Sum lintegral dens trans 90673e070f16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L92-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBergmanDensChartSum.lean#L92-L154

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_lintegral_dens_trans_90673e070f16 (dV : SmoothVolume A) (j k : Fin A.n)
    (f : (Fin D → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y in ((A.chart j).symm.trans (A.chart k)).source, f y * ENNReal.ofReal (dV.dens j y) =
      ∫⁻ y in ((A.chart j).symm.trans (A.chart k)).source,
        ENNReal.ofReal (Complex.normSq (jacC ((A.chart j).symm.trans (A.chart k)) y).det) *
          (f y * ENNReal.ofReal (dV.dens k (((A.chart j).symm.trans (A.chart k)) y))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BergmanDensChartSum».«lintegral_dens_trans» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_lintegral_dens_trans_90673e070f16
