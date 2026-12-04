-- Prove2me | Theorems.hex_df.hex_a6.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_mul_e3ac0388243e
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_mul_e3ac0388243e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:10:05.177609+00:00
-- url     : https://prove2.me/theorems/dfa6561d-1074-5aac-b095-98fe206b4d2c
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart gram add mul e3ac0388243e: P2 M Ground Theory Heights  Theta Iso Frames Chart gram add mul e3ac0388243e
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart gram add mul e3ac0388243e construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart gram add mul e3ac0388243e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L117-L123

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_mul_e3ac0388243e (hH : IsHermitianFor (conjHom K E) H) (X Z : Matrix ι (Fin p) (R ⊗[K] E))
    (T : Matrix (Fin p) (Fin p) (R ⊗[K] E)) :
    gram K E R H (X + Z * T) = gram K E R H X + cT K E R (framePair K E R H Z X) * T +
      cT K E R T * framePair K E R H Z X + cT K E R T * gram K E R H Z * T := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«gram_add_mul» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_gram_add_mul_e3ac0388243e
