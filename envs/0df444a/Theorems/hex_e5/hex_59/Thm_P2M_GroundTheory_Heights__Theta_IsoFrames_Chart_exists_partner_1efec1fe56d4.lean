-- Prove2me | Theorems.hex_e5.hex_59.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_exists_partner_1efec1fe56d4
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_exists_partner_1efec1fe56d4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:09:23.122734+00:00
-- url     : https://prove2.me/theorems/e559836d-b05d-5f3b-9261-566c7e037609
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart exists partner 1efec1fe56d4: P2 M Ground Theory Heights  Theta Iso Frames Chart exists partner 1efec1fe56d4
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart exists partner 1efec1fe56d4 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart exists partner 1efec1fe56d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L160-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L160-L187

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_exists_partner_1efec1fe56d4 [CharZero K] (hH : IsHermitianFor (conjHom K E) H) (hHu : IsUnit H.det)
    {Y : Matrix ι (Fin p) (R ⊗[K] E)} (hY : IsFree Y) (hY0 : gram K E R H Y = 0) :
    ∃ Z : Matrix ι (Fin p) (R ⊗[K] E), gram K E R H Z = 0 ∧ framePair K E R H Z Y = 1 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«exists_partner» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_exists_partner_1efec1fe56d4
