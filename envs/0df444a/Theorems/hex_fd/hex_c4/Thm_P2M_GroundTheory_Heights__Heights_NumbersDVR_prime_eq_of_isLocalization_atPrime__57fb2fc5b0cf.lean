-- Prove2me | Theorems.hex_fd.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime__57fb2fc5b0cf
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime__57fb2fc5b0cf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:29:28.040059+00:00
-- url     : https://prove2.me/theorems/fdc4c08a-12d5-417a-92d1-743ad8173bd8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime  57fb2fc5b0cf: P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime  57fb2fc5b0cf
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime  57fb2fc5b0cf construction uses the P2 M Ground Theory Heights  Heights Numbers DVR prime eq of is Localization at Prime  57fb2fc5b0cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocMaxPoint.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocMaxPoint.lean#L13-L22

import Mathlib
import Definitions.hex_b9.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxPointCut
import Definitions.hex_ba.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocMaxPoint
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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime__57fb2fc5b0cf {F : Type*} [Field F] {B R : Subring F} (h : B ≤ R)
    (𝔭₁ 𝔭₂ : Ideal B) [𝔭₁.IsPrime] [𝔭₂.IsPrime]
    (hl₁ : letI := (Subring.inclusion h).toAlgebra; IsLocalization.AtPrime R 𝔭₁)
    (hl₂ : letI := (Subring.inclusion h).toAlgebra; IsLocalization.AtPrime R 𝔭₂) : 𝔭₁ = 𝔭₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«prime_eq_of_isLocalization_atPrime'» := P2M_GroundTheory_Heights__Heights_NumbersDVR_prime_eq_of_isLocalization_atPrime__57fb2fc5b0cf
