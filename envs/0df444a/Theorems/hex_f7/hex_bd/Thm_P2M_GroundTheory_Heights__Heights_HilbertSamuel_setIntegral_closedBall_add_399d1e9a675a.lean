-- Prove2me | Theorems.hex_f7.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_setIntegral_closedBall_add_399d1e9a675a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_setIntegral_closedBall_add_399d1e9a675a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:08.056155+00:00
-- url     : https://prove2.me/theorems/f7bd4cf1-642b-51fa-bb96-e76112adbcc3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel set Integral closed Ball add 399d1e9a675a: P2 M Ground Theory Heights  Heights Hilbert Samuel set Integral closed Ball add 399d1e9a675a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel set Integral closed Ball add 399d1e9a675a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel set Integral closed Ball add 399d1e9a675a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnifBergmanLocal.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnifBergmanLocal.lean#L49-L58

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnifBergmanLocal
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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_setIntegral_closedBall_add_399d1e9a675a (y : Fin D → ℂ) (ρ : ℝ) (H : (Fin D → ℂ) → ℝ) :
    ∫ z in Metric.closedBall (0 : Fin D → ℂ) ρ, H (y + z) =
      ∫ w in Metric.closedBall y ρ, H w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«setIntegral_closedBall_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_setIntegral_closedBall_add_399d1e9a675a
