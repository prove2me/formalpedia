-- Prove2me | Theorems.hex_dd.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_ideal_eq_top_of_pow_mem_9e7defdaf74f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_ideal_eq_top_of_pow_mem_9e7defdaf74f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:04:06.394498+00:00
-- url     : https://prove2.me/theorems/ddd9f95b-3320-504a-aa42-743bfeffa9c9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model ideal eq top of pow mem 9e7defdaf74f: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model ideal eq top of pow mem 9e7defdaf74f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model ideal eq top of pow mem 9e7defdaf74f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model ideal eq top of pow mem 9e7defdaf74f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L16-L27

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_ideal_eq_top_of_pow_mem_9e7defdaf74f {A : Type} [CommRing A] (J : Ideal A) {m : ℕ} (hm0 : m ≠ 0) (e : ℕ)
    (hm : (m : A) ^ e ∈ J) (hp : ∀ p ∈ m.primeFactors, J ⊔ Ideal.span {(p : A)} = ⊤) : J = ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«ideal_eq_top_of_pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_ideal_eq_top_of_pow_mem_9e7defdaf74f
