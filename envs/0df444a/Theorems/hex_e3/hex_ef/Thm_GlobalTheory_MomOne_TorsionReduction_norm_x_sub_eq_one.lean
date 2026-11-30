-- Prove2me | Theorems.hex_e3.hex_ef.Thm_GlobalTheory_MomOne_TorsionReduction_norm_x_sub_eq_one
-- name    : GlobalTheory.MomOne.TorsionReduction.norm_x_sub_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:06:42.54234+00:00
-- url     : https://prove2.me/theorems/e3efad78-0ddb-55da-b347-1250c857a6db
-- title:
--   Torsion Reduction: norm x sub eq one
-- statement:
--   The Torsion Reduction construction uses the norm x sub eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L352-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L352-L409

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.MomOne.TorsionReduction.norm_x_sub_eq_one {W : Affine K} (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1)
    (h₃ : ‖W.a₃‖ ≤ 1) (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1) (hΔ : ‖W.Δ‖ = 1) {x₁ x₂ y₁ y₂ : K}
    (k₁ : W.Equation x₁ y₁) (k₂ : W.Equation x₂ y₂) (hx : x₁ ≠ x₂) (i₁ : ‖x₁‖ ≤ 1) (i₂ : ‖x₂‖ ≤ 1)
    (i₃ : ‖W.addX x₁ x₂ ((y₁ - y₂) / (x₁ - x₂))‖ ≤ 1)
    (i₄ : ‖W.addX x₁ x₂ ((y₁ - W.negY x₂ y₂) / (x₁ - x₂))‖ ≤ 1) : ‖x₁ - x₂‖ = 1 := by sorry
