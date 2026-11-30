-- Prove2me | Theorems.hex_ea.hex_f2.Thm_Ehrhart_BergmanJetJointHolomorphicConvexTransfer_convexOn_momentWeakHolomorphicEnvelopeLogPartition_Ioi_of_strict
-- name    : Ehrhart.BergmanJetJointHolomorphicConvexTransfer.convexOn_momentWeakHolomorphicEnvelopeLogPartition_Ioi_of_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:09.94113+00:00
-- url     : https://prove2.me/theorems/eaf2258d-f152-433b-a7e0-db21ea8fd7e3
-- title:
--   Ehrhart.BergmanJetJointHolomorphicConvexTransfer.convexOn_momentWeakHolomorphicEnvelopeLogPartition_Ioi_of_strict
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
open Ehrhart.BergmanJetJointHolomorphicConvexTransfer
open Set Function Filter MeasureTheory
open TorusCharacters WeightedTorusHilbert MomentOptimizer MomentTargetGeodesic MomentFirstVariation
open MomentRegularity BergmanJetTorusEnvelope BergmanJetPartitionEndpoint
open BergmanJetJointHolomorphicStrictSchur BergmanJetJointHolomorphicPhysicalApproximation
open JetEnvelopeSlopeConvergence LogPartitionConvexity
open scoped BigOperators ENNReal Topology

theorem Ehrhart.BergmanJetJointHolomorphicConvexTransfer.convexOn_momentWeakHolomorphicEnvelopeLogPartition_Ioi_of_strict
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : LogSpace n) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 (0 : ℝ)))
    (hε₀ : ∀ k : ℕ, 0 ≤ ε k)
    (hε₁ : ∀ k : ℕ, ε k ≤ 1)
    (hstrict : ∀ k : ℕ,
      ConvexOn ℝ (Set.Ioi 0)
        (sourceLogPartition
          (momentWeakHolomorphicStrictJointTorusWeight
            K F htransport p (ε k) k))) :
    ConvexOn ℝ (Set.Ioi 0)
      (sourceLogPartition
        (fun (t : ℝ) (q : LogTorus n) =>
          momentTorusEnvelopeTimeSlice K F htransport p q t)) := by sorry
