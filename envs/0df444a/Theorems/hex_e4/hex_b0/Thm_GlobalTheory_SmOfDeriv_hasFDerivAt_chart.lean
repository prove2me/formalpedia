-- Prove2me | Theorems.hex_e4.hex_b0.Thm_GlobalTheory_SmOfDeriv_hasFDerivAt_chart
-- name    : GlobalTheory.SmOfDeriv.hasFDerivAt_chart
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:24:19.538664+00:00
-- url     : https://prove2.me/theorems/e4b0bed4-cb55-536a-900f-40e235063b95
-- title:
--   Sm Of Deriv: has FDeriv At chart
-- statement:
--   The Sm Of Deriv construction uses the has FDeriv At chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmoothOfChartDerivativesAtIdentity.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmoothOfChartDerivativesAtIdentity.lean#L49-L71

import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_f2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmoothOfChartDerivativesAtIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open scoped ContDiff
open GlobalTheory GlobalTheory.SmOfDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.SmOfDeriv.hasFDerivAt_chart {f : GA E a → ℂ} {ι : Type} [Fintype ι] {fs : ι → GA E a → ℂ}
    {ℓ : ι → (Lie E a →L[ℝ] ℂ)} (hd : ∀ g, HasFDerivAt (chart f g) (∑ i, fs i g • ℓ i) (oneL E a))
    (g : GA E a) {z : Lie E a} (hz : z ∈ invSet E a) :
    HasFDerivAt (chart f g) (∑ i, chart (fs i) g z • compLmul (ℓ i) (toL (Matrix.of z)⁻¹)) z := by sorry
