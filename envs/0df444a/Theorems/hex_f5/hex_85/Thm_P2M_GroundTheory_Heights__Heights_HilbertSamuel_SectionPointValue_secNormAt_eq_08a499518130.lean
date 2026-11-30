-- Prove2me | Theorems.hex_f5.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_secNormAt_eq_08a499518130
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_secNormAt_eq_08a499518130
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:01:05.111406+00:00
-- url     : https://prove2.me/theorems/f585b2c2-ce4d-5a4a-beec-5cf4fbf49903
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value sec Norm At eq 08a499518130: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value sec Norm At eq 08a499518130
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value sec Norm At eq 08a499518130 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value sec Norm At eq 08a499518130 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L157-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L157-L172

import Mathlib
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_secNormAt_eq_08a499518130 {y : (Σ k, ι k) → Ω} {A : HermLine ι} {n : ℕ} {s : Ω} (hs : s ∈ chartLat y A.a n)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) : secNormAt y A n s z = ‖val y A n s z‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPointValue».«secNormAt_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_secNormAt_eq_08a499518130
