-- Prove2me | Theorems.hex_fe.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_mem_gammaVecInf_scale_3eece1895024
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_mem_gammaVecInf_scale_3eece1895024
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:11.412277+00:00
-- url     : https://prove2.me/theorems/fe23be71-4107-5c2e-ba16-d241cb088587
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements mem gamma Vec Inf scale 3eece1895024: P2 M Ground Theory Heights  Heights Nine Statements mem gamma Vec Inf scale 3eece1895024
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements mem gamma Vec Inf scale 3eece1895024 construction uses the P2 M Ground Theory Heights  Heights Nine Statements mem gamma Vec Inf scale 3eece1895024 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L175-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L175-L194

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_mem_gammaVecInf_scale_3eece1895024 (L : Submodule (𝓞 E) (Fin N → E)) (v₀ : Fin N → E) (g : RealPts V) :
    g ∈ gammaVecInf V L v₀ ↔ realScale V n hn g ∈ gammaVecInf (scaleSpace V n hn) L v₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«mem_gammaVecInf_scale» := P2M_GroundTheory_Heights__Heights_NineStatements_mem_gammaVecInf_scale_3eece1895024
