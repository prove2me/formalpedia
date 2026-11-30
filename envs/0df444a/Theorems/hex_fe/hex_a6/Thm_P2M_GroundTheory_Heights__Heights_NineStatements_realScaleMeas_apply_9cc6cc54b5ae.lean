-- Prove2me | Theorems.hex_fe.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_realScaleMeas_apply_9cc6cc54b5ae
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_realScaleMeas_apply_9cc6cc54b5ae
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:12.959181+00:00
-- url     : https://prove2.me/theorems/fea67f80-c53a-546f-946e-67b0753e310d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements real Scale Meas apply 9cc6cc54b5ae: P2 M Ground Theory Heights  Heights Nine Statements real Scale Meas apply 9cc6cc54b5ae
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements real Scale Meas apply 9cc6cc54b5ae construction uses the P2 M Ground Theory Heights  Heights Nine Statements real Scale Meas apply 9cc6cc54b5ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L173-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L173-L173

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (V : HermSpace E N) (n : ℕ) (hn : 0 < n)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_realScaleMeas_apply_9cc6cc54b5ae (g : RealPts V) : realScaleMeas V n hn g = realScale V n hn g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«realScaleMeas_apply» := P2M_GroundTheory_Heights__Heights_NineStatements_realScaleMeas_apply_9cc6cc54b5ae
