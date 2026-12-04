-- Prove2me | Theorems.hex_e8.hex_e7.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_shiftT_2dd97b034f47
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_shiftT_2dd97b034f47
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:09:20.56399+00:00
-- url     : https://prove2.me/theorems/e8e7af57-e8f3-5908-9b30-ad12e96fcc46
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart gram add shift T 2dd97b034f47: P2 M Ground Theory Heights  Theta Iso Frames Chart gram add shift T 2dd97b034f47
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart gram add shift T 2dd97b034f47 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart gram add shift T 2dd97b034f47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L134-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L134-L153

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {H : Matrix ι ι E}

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_shiftT_2dd97b034f47 [CharZero K] (hH : IsHermitianFor (conjHom K E) H)
    {Z : Matrix ι (Fin p) (R ⊗[K] E)} (hZ : gram K E R H Z = 0) {X : Matrix ι (Fin p) (R ⊗[K] E)}
    (hX : IsUnit (framePair K E R H Z X).det) {S : Matrix (Fin p) (Fin p) (R ⊗[K] E)}
    (hS : cT K E R S = S) :
    gram K E R H (X + Z * shiftT (H := H) Z X S) = gram K E R H X + S := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«gram_add_shiftT» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_shiftT_2dd97b034f47
