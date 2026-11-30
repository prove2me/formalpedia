-- Prove2me | Theorems.hex_ea.hex_3a.Thm_GroundTheory_Automorphic_GodementJacquet_measurePreserving_mul_right
-- name    : GroundTheory.Automorphic.GodementJacquet.measurePreserving_mul_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:25:23.696872+00:00
-- url     : https://prove2.me/theorems/ea3a9824-7ee2-5476-95b5-5ecd3f17bd61
-- title:
--   Godement Jacquet: measure Preserving mul right
-- statement:
--   The Godement Jacquet construction uses the measure Preserving mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedTensor.lean#L244-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedTensor.lean#L244-L286

import Mathlib
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
import Definitions.hex_68.hex_1d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory GJMatrix
open scoped NNReal
open ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
variable [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle)

theorem GroundTheory.Automorphic.GodementJacquet.measurePreserving_mul_right {y : GL (Fin n) F} (hy : y ∈ integralGL F n) :
    MeasurePreserving (mulRightEquiv y)
      (matrixMeasure (LocalField.selfDualMeasure ψ)) (matrixMeasure (LocalField.selfDualMeasure ψ)) := by sorry
