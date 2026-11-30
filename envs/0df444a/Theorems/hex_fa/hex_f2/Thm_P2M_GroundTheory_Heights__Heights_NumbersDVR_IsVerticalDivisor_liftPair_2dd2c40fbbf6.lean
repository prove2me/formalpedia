-- Prove2me | Theorems.hex_fa.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_liftPair_2dd2c40fbbf6
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_liftPair_2dd2c40fbbf6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:27.278902+00:00
-- url     : https://prove2.me/theorems/faf29717-8e8b-489a-8ed8-a4dd4fc55078
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor lift Pair 2dd2c40fbbf6: P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor lift Pair 2dd2c40fbbf6
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor lift Pair 2dd2c40fbbf6 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Is Vertical Divisor lift Pair 2dd2c40fbbf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L87-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L87-L123

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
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
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} {ι : K → Type} {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {M M' : ℕ} {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_liftPair_2dd2c40fbbf6 [DecidableEq K] {y : (Σ k, ι k) → Ω} {pt : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ}
    (hpt : ∀ p : Σ k, ι k, pt ⟨some (some p.1), p.2⟩ = algebraMap Ω Φ (y p)) {ϖ : O} {b : K → ℤ}
    {f g : MRing ι O} (hD : IsVerticalDivisor (pointIdeal O y) ϖ b f g) :
    IsVerticalDivisor (pointIdeal O pt) ϖ (liftPairDeg b) (liftPairForm M M' f) (liftPairForm M M' g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«IsVerticalDivisor».«liftPair» := P2M_GroundTheory_Heights__Heights_NumbersDVR_IsVerticalDivisor_liftPair_2dd2c40fbbf6
