-- Prove2me | Theorems.hex_e1.hex_fb.Thm_P2M_GroundTheory_Heights__Theta_measurableEmbedding_adelicCoord_symm_c2e3edff21c0
-- name    : P2M_GroundTheory_Heights__Theta_measurableEmbedding_adelicCoord_symm_c2e3edff21c0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:21:46.593078+00:00
-- url     : https://prove2.me/theorems/e1fb1eba-cca7-505f-8ac8-28cb8d095d46
-- title:
--   P2 M Ground Theory Heights  Theta measurable Embedding adelic Coord symm c2e3edff21c0: P2 M Ground Theory Heights  Theta measurable Embedding adelic Coord symm c2e3edff21c0
-- statement:
--   The P2 M Ground Theory Heights  Theta measurable Embedding adelic Coord symm c2e3edff21c0 construction uses the P2 M Ground Theory Heights  Theta measurable Embedding adelic Coord symm c2e3edff21c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AdelicFourier.lean#L56-L58

import Mathlib
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix Module TensorProduct
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical nonZeroDivisors
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K]
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem P2M_GroundTheory_Heights__Theta_measurableEmbedding_adelicCoord_symm_c2e3edff21c0 (b : Basis ι K X) :
    MeasurableEmbedding (adelicCoord b).symm := by sorry

alias «GroundTheory».«Heights₂».«Theta».«measurableEmbedding_adelicCoord_symm» := P2M_GroundTheory_Heights__Theta_measurableEmbedding_adelicCoord_symm_c2e3edff21c0
