-- Prove2me | Theorems.hex_dd.hex_f1.Thm_GlobalTheory_CompanionTheory_LocVan_integral_eq_zero_of_unfolding
-- name    : GlobalTheory.CompanionTheory.LocVan.integral_eq_zero_of_unfolding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:04:41.993134+00:00
-- url     : https://prove2.me/theorems/ddf19ec7-e74b-5a83-8d2e-6c206ca14574
-- title:
--   Loc Van: integral eq zero of unfolding
-- statement:
--   The Loc Van construction uses the integral eq zero of unfolding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnfoldWeightedAverage.lean#L9-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralUnfoldWeightedAverage.lean#L9-L94

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_c3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnfoldWeightedAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan

theorem GlobalTheory.CompanionTheory.LocVan.integral_eq_zero_of_unfolding {G H : Type} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ] [MeasurableSpace H] (ν : Measure H)
    [SFinite ν] (u : H → G) (hu : Measurable u) (w ρ : G → ℝ≥0∞) (F : G → ℂ)
    (hw : Measurable w) (hρ : Measurable ρ) (hF : Measurable F)
    (hw1 : ∀ g, ∫⁻ h, w ((u h)⁻¹ * g) ∂ν = 1) (hρu : ∀ h g, ρ (u h * g) = ρ g)
    (hF0 : ∀ q, ∫ h, F (u h * q) ∂ν = 0) : ∫ g, F g * ((ρ g).toReal : ℂ) ∂μ = 0 := by sorry
