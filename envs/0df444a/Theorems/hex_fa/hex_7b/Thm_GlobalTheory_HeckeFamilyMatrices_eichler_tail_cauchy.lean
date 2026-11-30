-- Prove2me | Theorems.hex_fa.hex_7b.Thm_GlobalTheory_HeckeFamilyMatrices_eichler_tail_cauchy
-- name    : GlobalTheory.HeckeFamilyMatrices.eichler_tail_cauchy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:09:00.836033+00:00
-- url     : https://prove2.me/theorems/fa7b9c16-133e-5eff-9f8d-efe4f316b5ab
-- title:
--   Hecke Family Matrices: eichler tail cauchy
-- statement:
--   The Hecke Family Matrices construction uses the eichler tail cauchy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromITailExponentialDecay.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromITailExponentialDecay.lean#L14-L34

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CauchyParallelogramUpperHalfPlaneStatement
import Definitions.hex_16.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLeStatement
import Definitions.hex_a7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZeroStatement
import Definitions.hex_ab.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromITailExponentialDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open MeasureTheory Filter Topology Set
open GlobalTheory GlobalTheory.HeckeFamilyMatrices

theorem GlobalTheory.HeckeFamilyMatrices.eichler_tail_cauchy (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ) (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) (hc : 0 < c)
    (hb : ∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) (hτ : 1 ≤ τ.im) :
    (τ - Complex.I) * ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I)) =
      Complex.I * (∫ s in Ioi (0:ℝ), g (Complex.I + s * Complex.I)) -
        Complex.I * (∫ s in Ioi (0:ℝ), g (τ + s * Complex.I)) := by sorry
