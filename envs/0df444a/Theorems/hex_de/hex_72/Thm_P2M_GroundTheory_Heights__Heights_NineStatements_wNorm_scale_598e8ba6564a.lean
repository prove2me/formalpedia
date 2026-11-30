-- Prove2me | Theorems.hex_de.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_scale_598e8ba6564a
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_scale_598e8ba6564a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:12.984576+00:00
-- url     : https://prove2.me/theorems/de729825-64b7-59fb-bcd9-436d12fb0675
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements w Norm scale 598e8ba6564a: P2 M Ground Theory Heights  Heights Nine Statements w Norm scale 598e8ba6564a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements w Norm scale 598e8ba6564a construction uses the P2 M Ground Theory Heights  Heights Nine Statements w Norm scale 598e8ba6564a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L86-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L86-L96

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_scale_598e8ba6564a {V : HermSpace E N} (M : Majorant V) (n : ℕ) (hn : 0 < n) (c : InfinitePlace E → ℝ)
    (x : InfinitePlace E → Fin N → ℂ) :
    wNorm (scaleMaj M n hn) (fun w => c w / n) x = wNorm M c x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«wNorm_scale» := P2M_GroundTheory_Heights__Heights_NineStatements_wNorm_scale_598e8ba6564a
