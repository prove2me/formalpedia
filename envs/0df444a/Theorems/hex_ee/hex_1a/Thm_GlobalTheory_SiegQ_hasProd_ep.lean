-- Prove2me | Theorems.hex_ee.hex_1a.Thm_GlobalTheory_SiegQ_hasProd_ep
-- name    : GlobalTheory.SiegQ.hasProd_ep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:41:06.204201+00:00
-- url     : https://prove2.me/theorems/ee1a89f0-514e-4902-b153-b0d61419c034
-- title:
--   Sieg Q: has Prod ep
-- statement:
--   The Sieg Q construction uses the has Prod ep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L234-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedSiegelUnitQExpansionCoeffsIntegral.lean#L234-L243

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}

theorem GlobalTheory.SiegQ.hasProd_ep {M : ℕ} (hM : 0 < M) {w : ℂ} (hw : ‖w‖ ≤ 1)
    {e : ℕ} (he : 0 < e) {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun m : ℕ => 1 - w * z ^ (e + m * M)) (_root_.GlobalTheory.SiegQ.ep M w e z) := by sorry
