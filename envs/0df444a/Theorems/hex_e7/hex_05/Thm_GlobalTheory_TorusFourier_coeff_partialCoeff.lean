-- Prove2me | Theorems.hex_e7.hex_05.Thm_GlobalTheory_TorusFourier_coeff_partialCoeff
-- name    : GlobalTheory.TorusFourier.coeff_partialCoeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:34:10.823425+00:00
-- url     : https://prove2.me/theorems/e7058a05-2b3c-5fa0-8bae-ab68eadd9aef
-- title:
--   Torus Fourier: coeff partial Coeff
-- statement:
--   The Torus Fourier construction uses the coeff partial Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L373-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L373-L395

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
open Classical

theorem GlobalTheory.TorusFourier.coeff_partialCoeff (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x)
    {ν : W₁ →ₗ[ℝ] ℝ} (hν : ∀ l ∈ L₁, ∃ k : ℤ, ν l = k)
    {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ L, ∃ k : ℤ, χ l = k) :
    coeff μ D (partialCoeff μ₁ D₁ j f ν) χ = if χ ∘ₗ j = ν then coeff μ D f χ else 0 := by sorry
