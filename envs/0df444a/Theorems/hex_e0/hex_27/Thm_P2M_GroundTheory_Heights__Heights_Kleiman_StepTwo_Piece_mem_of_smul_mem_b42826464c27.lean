-- Prove2me | Theorems.hex_e0.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_of_smul_mem_b42826464c27
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_of_smul_mem_b42826464c27
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:34:11.615137+00:00
-- url     : https://prove2.me/theorems/e027db37-9cab-5e10-9080-fe26f069c731
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem of smul mem b42826464c27: P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem of smul mem b42826464c27
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem of smul mem b42826464c27 construction uses the P2 M Ground Theory Heights  Heights Kleiman Step Two Piece mem of smul mem b42826464c27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L348-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PStepTwoPiece.lean#L348-L434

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
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E]
  (N₀ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x) (c : ℤ)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_of_smul_mem_b42826464c27 (hpp : pp.IsPrime)
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I : Chart x) {q : Ω} (hq : q ∈ (Q.twist (twistSys S x (c - e))).sub I)
    (hqg : q • g ∈ ((N₀.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) :
    q ∈ ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)).sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«StepTwo».«Piece».«mem_of_smul_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_of_smul_mem_b42826464c27
