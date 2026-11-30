-- Prove2me | Theorems.hex_fe.hex_9a.Thm_Ehrhart_BergmanJetDiagonalObservableLatticeIdentity_integral_momentNormalizedDiagonal_eq_laurentObservable_average
-- name    : Ehrhart.BergmanJetDiagonalObservableLatticeIdentity.integral_momentNormalizedDiagonal_eq_laurentObservable_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:15.527216+00:00
-- url     : https://prove2.me/theorems/fe9a78de-f79e-4482-a1e6-8ff10a36a238
-- title:
--   Ehrhart.BergmanJetDiagonalObservableLatticeIdentity.integral_momentNormalizedDiagonal_eq_laurentObservable_average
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
open Ehrhart.BergmanJetDiagonalObservableLatticeIdentity
open Set Function Filter MeasureTheory
open BergmanMonomials BergmanNormalization LatticeAsymptotics MonomialIntegrability MomentOptimizer
open MomentFirstVariation MomentTargetGeodesic MomentRegularity MomentWeakBergmanProbabilityEndpoint
open scoped BigOperators ENNReal NNReal Topology

theorem Ehrhart.BergmanJetDiagonalObservableLatticeIdentity.integral_momentNormalizedDiagonal_eq_laurentObservable_average
    {n k : ℕ} (K : CenteredBody n) (hk : 0 < k)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (f : Space n → ℝ)
    (hf : Continuous f)
    (C : ℝ)
    (hC : ∀ x : Space n, |f x| ≤ C) :
    (∫ x : Space n,
      f x * normalizedDiagonalDensity
        K k (momentNormalizedPotential F) x
      ∂(volume : Measure (Space n))) =
      (∑' u : monomialIndex K k,
        momentNormalizedLaurentObservable
          F k f (u : Space n)) /
        (bergmanDimension K k : ℝ) := by sorry
