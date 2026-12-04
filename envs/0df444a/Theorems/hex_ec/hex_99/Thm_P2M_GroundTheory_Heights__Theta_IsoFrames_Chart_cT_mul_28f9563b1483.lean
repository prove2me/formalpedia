-- Prove2me | Theorems.hex_ec.hex_99.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:09:30.811493+00:00
-- url     : https://prove2.me/theorems/ec99dbf8-0c0f-515d-9983-74bf2b20f7d3
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart c T mul 28f9563b1483: P2 M Ground Theory Heights  Theta Iso Frames Chart c T mul 28f9563b1483
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart c T mul 28f9563b1483 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart c T mul 28f9563b1483 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L43-L45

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483 {l m n : Type*} [Fintype m] (M : Matrix l m (R ⊗[K] E)) (N : Matrix m n (R ⊗[K] E)) :
    cT K E R (M * N) = cT K E R N * cT K E R M := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«cT_mul» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
