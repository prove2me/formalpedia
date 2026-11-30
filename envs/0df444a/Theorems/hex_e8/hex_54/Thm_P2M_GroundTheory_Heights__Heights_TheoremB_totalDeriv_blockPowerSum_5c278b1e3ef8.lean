-- Prove2me | Theorems.hex_e8.hex_54.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_blockPowerSum_5c278b1e3ef8
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_blockPowerSum_5c278b1e3ef8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:25:30.974796+00:00
-- url     : https://prove2.me/theorems/e8546096-5953-4a68-9b6a-881408d0138a
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B total Deriv block Power Sum 5c278b1e3ef8: P2 M Ground Theory Heights  Heights Theorem B total Deriv block Power Sum 5c278b1e3ef8
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B total Deriv block Power Sum 5c278b1e3ef8 construction uses the P2 M Ground Theory Heights  Heights Theorem B total Deriv block Power Sum 5c278b1e3ef8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTotFormula.lean#L28-L45

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_blockPowerSum_5c278b1e3ef8 (d : IndexData) (τ σ : Fin d.f) (k : ℕ) :
    totalDeriv d τ (RestTerms.blockPowerSum d.f d.N k σ) =
      if σ = τ then C (k : ℚ) * RestTerms.blockPowerSum d.f d.N (k - 1) τ else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«totalDeriv_blockPowerSum» := P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_blockPowerSum_5c278b1e3ef8
