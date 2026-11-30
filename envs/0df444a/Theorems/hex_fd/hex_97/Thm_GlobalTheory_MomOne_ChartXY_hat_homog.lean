-- Prove2me | Theorems.hex_fd.hex_97.Thm_GlobalTheory_MomOne_ChartXY_hat_homog
-- name    : GlobalTheory.MomOne.ChartXY.hat_homog
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:52:39.613209+00:00
-- url     : https://prove2.me/theorems/fd97d0c3-8436-54a3-9861-1436d115d217
-- title:
--   Chart XY: hat homog
-- statement:
--   The Chart XY construction uses the hat homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralWeierstrassChartXyUnitSeries.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralWeierstrassChartXyUnitSeries.lean#L123-L138

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChartXY
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.ChartXY.hat_homog (ι : ℂ ≃+* ℂ_[q]) {ℓ : ℂ_[q]⟦X⟧} (hℓ : constantCoeff ℓ = 0) (D : Polynomial ℂ) (j : ℕ)
    {u w : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w 0) {v ys : ℂ_[q]⟦X⟧}
    (hU : hat ι ℓ u = X * v) (hW : hat ι ℓ w * ys = X ^ 3) :
    hat ι ℓ (homog D j u w) * ys ^ j =
      X ^ j * ∑ i ∈ Finset.range (j + 1), C (ι (D.coeff i)) * X ^ (2 * (j - i)) * (v * ys) ^ i := by sorry
