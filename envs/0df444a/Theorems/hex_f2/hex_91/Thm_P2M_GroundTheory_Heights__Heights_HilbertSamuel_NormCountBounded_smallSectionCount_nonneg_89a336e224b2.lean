-- Prove2me | Theorems.hex_f2.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_nonneg_89a336e224b2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_nonneg_89a336e224b2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:35.082132+00:00
-- url     : https://prove2.me/theorems/f29102fd-6f4b-5b61-bc2c-21eb51befb09
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count nonneg 89a336e224b2: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count nonneg 89a336e224b2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count nonneg 89a336e224b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L77-L78

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_nonneg_89a336e224b2 (P : ℕ → Ω → Prop) (La : ℕ → AddSubgroup Ω) (τ : ℕ) : 0 ≤ smallSectionCount P La τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«smallSectionCount_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_nonneg_89a336e224b2
