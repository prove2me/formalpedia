-- Prove2me | Theorems.hex_e2.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_eq_C_blowUpEval_mul_X_pow_97ec2b953efb
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_eq_C_blowUpEval_mul_X_pow_97ec2b953efb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:12:17.493128+00:00
-- url     : https://prove2.me/theorems/e27e5661-1a53-51e7-97c4-c022c484c0e9
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst eq C blow Up Eval mul X pow 97ec2b953efb: P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst eq C blow Up Eval mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst eq C blow Up Eval mul X pow 97ec2b953efb construction uses the P2 M Ground Theory Heights  Heights Numbers DVR aeval blow Up Subst eq C blow Up Eval mul X pow 97ec2b953efb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpLocRingInj.lean#L51-L58

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_eq_C_blowUpEval_mul_X_pow_97ec2b953efb (P : Ideal (MRing ι R)) (u : J → MRing ι R)
    {G : MRing (extIdx ι J) R} {b : Option K → ℕ} (hG : IsMultiHomog G b) :
    aeval (blowUpSubst P u) G = Polynomial.C (blowUpEval P u G) * Polynomial.X ^ b none := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«aeval_blowUpSubst_eq_C_blowUpEval_mul_X_pow» := P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_eq_C_blowUpEval_mul_X_pow_97ec2b953efb
