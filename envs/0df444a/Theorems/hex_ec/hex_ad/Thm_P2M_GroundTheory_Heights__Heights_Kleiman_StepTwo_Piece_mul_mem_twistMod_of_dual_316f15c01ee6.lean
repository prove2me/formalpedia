-- Prove2me | Theorems.hex_ec.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mul_mem_twistMod_of_dual_316f15c01ee6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mul_mem_twistMod_of_dual_316f15c01ee6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:03.896254+00:00
-- url     : https://prove2.me/theorems/ecad43ce-9f56-5c24-87c0-e333cea5bcb6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mul mem twist Mod of dual 316f15c01ee6: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mul mem twist Mod of dual 316f15c01ee6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mul mem twist Mod of dual 316f15c01ee6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mul mem twist Mod of dual 316f15c01ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L100-L110

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mul_mem_twistMod_of_dual_316f15c01ee6 (Q : SubSystem S x Ω) (I : Chart x) {k : ℤ} {q' z : Ω}
    (hq' : ∀ a ∈ Q.sub I, q' * a ∈ chartRing S x I) (hz : z ∈ (Q.twist (twistSys S x k)).sub I) :
    q' * z ∈ twistMod S x k I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«mul_mem_twistMod_of_dual» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mul_mem_twistMod_of_dual_316f15c01ee6
