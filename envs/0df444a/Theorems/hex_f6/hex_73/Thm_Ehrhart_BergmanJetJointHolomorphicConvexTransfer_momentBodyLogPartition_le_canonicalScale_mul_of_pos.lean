-- Prove2me | Theorems.hex_f6.hex_73.Thm_Ehrhart_BergmanJetJointHolomorphicConvexTransfer_momentBodyLogPartition_le_canonicalScale_mul_of_pos
-- name    : Ehrhart.BergmanJetJointHolomorphicConvexTransfer.momentBodyLogPartition_le_canonicalScale_mul_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:09.94113+00:00
-- url     : https://prove2.me/theorems/f6730c40-d4be-451a-8703-8f82cc91d0c3
-- title:
--   Ehrhart.BergmanJetJointHolomorphicConvexTransfer.momentBodyLogPartition_le_canonicalScale_mul_of_pos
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

theorem Ehrhart.BergmanJetJointHolomorphicConvexTransfer.momentBodyLogPartition_le_canonicalScale_mul_of_pos
    {n : ℕ} (K : CenteredBody n)
    (p : LogSpace n) {t : ℝ} (ht : 0 < t) :
    momentBodyLogPartition K p t ≤
      BodyScale.canonicalScale K * t := by sorry
