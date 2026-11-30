-- Prove2me | Theorems.hex_f5.hex_fd.Thm_GlobalTheory_MomOne_TorsionReduction_quad_le
-- name    : GlobalTheory.MomOne.TorsionReduction.quad_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:07:01.113938+00:00
-- url     : https://prove2.me/theorems/f5fd60d1-2ca5-5dee-9ec9-ee585a13a01e
-- title:
--   Torsion Reduction: quad le
-- statement:
--   The Torsion Reduction construction uses the quad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MulPowTwoLeTripleProdOfGe.lean#L31-L37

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

theorem GlobalTheory.MomOne.TorsionReduction.quad_le {y b r : K} {C : ℝ} (h : y ^ 2 + b * y = r) (hb : ‖b‖ ^ 2 ≤ C) (hr : ‖r‖ ≤ C) :
    ‖y‖ ^ 2 ≤ C := by sorry
