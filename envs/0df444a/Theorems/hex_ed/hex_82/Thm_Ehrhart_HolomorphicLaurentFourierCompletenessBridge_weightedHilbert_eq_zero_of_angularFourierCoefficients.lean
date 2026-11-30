-- Prove2me | Theorems.hex_ed.hex_82.Thm_Ehrhart_HolomorphicLaurentFourierCompletenessBridge_weightedHilbert_eq_zero_of_angularFourierCoefficients
-- name    : Ehrhart.HolomorphicLaurentFourierCompletenessBridge.weightedHilbert_eq_zero_of_angularFourierCoefficients
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:48.222718+00:00
-- url     : https://prove2.me/theorems/ed825454-b13f-4628-a801-7a2ba8a84d22
-- title:
--   Ehrhart.HolomorphicLaurentFourierCompletenessBridge.weightedHilbert_eq_zero_of_angularFourierCoefficients
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.HolomorphicLaurentFourierCompletenessBridge
open Set MeasureTheory Filter Complex
open scoped BigOperators ComplexConjugate ENNReal Topology InnerProductSpace
attribute [local instance] Ehrhart.HolomorphicLaurentFourierCompletenessBridge._p2m_local_instance_3610026555_13449
attribute [local instance] Ehrhart.HolomorphicLaurentFourierCompletenessBridge._p2m_local_instance_3610026555_13452

theorem Ehrhart.HolomorphicLaurentFourierCompletenessBridge.weightedHilbert_eq_zero_of_angularFourierCoefficients
    {n k : ℕ} (φ : Space n → ℝ)
    (f : WeightedTorusHilbert.weightedHilbert k φ)
    (hcoeff : ∀ m : Fin n → ℤ,
      ∀ᵐ x ∂(WeightedTorusHilbert.radialMeasure k φ),
        angularFourierCoefficient φ f m x = 0) :
    f = 0 := by sorry
