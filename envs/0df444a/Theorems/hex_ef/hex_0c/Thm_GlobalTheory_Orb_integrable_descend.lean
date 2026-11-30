-- Prove2me | Theorems.hex_ef.hex_0c.Thm_GlobalTheory_Orb_integrable_descend
-- name    : GlobalTheory.Orb.integrable_descend
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:27:30.38657+00:00
-- url     : https://prove2.me/theorems/ef0c3624-8ab1-5081-8ba0-83a8553bddc5
-- title:
--   Orb: integrable descend
-- statement:
--   The Orb construction uses the integrable descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L207-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MeasurePreservingRmulQuotMeas.lean#L207-L221

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H] [MeasurableSpace H] (T : Subgroup H) (dt : Measure T) (dh : Measure H)
variable {T dt dh}
variable [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
variable [LocallyCompactSpace H] [T2Space H]
variable (hT : IsClosed (T : Set H)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
include hT
variable [SFinite dh] [dh.IsMulLeftInvariant]

theorem GlobalTheory.Orb.integrable_descend [IsFiniteMeasureOnCompacts dh] {φ : H → ℂ} (hi : LeftInv T φ) (hc : Continuous φ)
    {C : Set H} (hC : IsCompact C) (h0 : ∀ x, φ x ≠ 0 → ∃ t ∈ T, t * x ∈ C) :
    Integrable (descend T φ) (quotMeas T dt dh) := by sorry
