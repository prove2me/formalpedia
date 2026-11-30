-- Prove2me | Theorems.hex_ee.hex_bf.Thm_Ehrhart_JetEnvelopeLocalGrowth_sourceLocalTorusBox_volume
-- name    : Ehrhart.JetEnvelopeLocalGrowth.sourceLocalTorusBox_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:50.716001+00:00
-- url     : https://prove2.me/theorems/eebfde50-e674-499b-8334-1a3794c66239
-- title:
--   Ehrhart.JetEnvelopeLocalGrowth.sourceLocalTorusBox_volume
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
open Ehrhart.JetEnvelopeLocalGrowth
open Set Filter MeasureTheory Module Metric Asymptotics
open ActualJetUpperEnvelope JetEnvelopeSlopeConvergence JetEnvelopeRightDerivative
open scoped BigOperators Topology ENNReal InnerProductSpace
universe u v

theorem Ehrhart.JetEnvelopeLocalGrowth.sourceLocalTorusBox_volume
    (n : ℕ) {δ : ℝ} (hδ : δ ≤ 1) :
    sourceTorusBaseMeasure n (sourceLocalTorusBox n δ) =
      (ENNReal.ofReal (2 * δ)) ^ n *
        (ENNReal.ofReal δ) ^ n := by sorry
