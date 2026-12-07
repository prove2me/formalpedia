-- Prove2me | Theorems.hex_ed.hex_ce.Thm_GlobalTheory_CompanionTheory_RSPlane_integral_plane_measure_sum_products
-- name    : GlobalTheory.CompanionTheory.RSPlane.integral_plane_measure_sum_products
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:10.921361+00:00
-- url     : https://prove2.me/theorems/edce604c-2e70-5740-a122-391108f6181f
-- title:
--   RSPlane: integral plane measure sum products
-- statement:
--   The RSPlane construction uses the integral plane measure sum products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergSeventhOfSecond.lean#L138-L143

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSPlane.integral_plane_measure_sum_products (ψ : AddChar F Circle) {n : ℕ} {A B : Fin n → F → ℂ}
    (hA : ∀ i, Integrable (A i) (selfDualMeasure ψ)) (hB : ∀ i, Integrable (B i) (selfDualMeasure ψ)) :
    ∫ r, ∑ i, A i (r 0) * B i (r 1) ∂m2 ψ =
      ∑ i, (∫ t, A i t ∂selfDualMeasure ψ) * ∫ t, B i t ∂selfDualMeasure ψ := by sorry
