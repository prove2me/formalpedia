-- Prove2me | Theorems.hex_e8.hex_ac.Thm_GroundTheory_Automorphic_GodementJacquet_integral_matrixTensor_add_unip
-- name    : GroundTheory.Automorphic.GodementJacquet.integral_matrixTensor_add_unip
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:26:18.941894+00:00
-- url     : https://prove2.me/theorems/e8ac50f5-af95-5ae6-b176-4da104a9d6d6
-- title:
--   Godement Jacquet: integral matrix Tensor add unip
-- statement:
--   The Godement Jacquet construction uses the integral matrix Tensor add unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedTensor.lean#L82-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedTensor.lean#L82-L107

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

theorem GroundTheory.Automorphic.GodementJacquet.integral_matrixTensor_add_unip (g : Fin n × Fin n → F → ℂ)
    {X : Matrix (Fin n) (Fin n) F} (hX : ∀ i j, β i ≠ β j → X i j = 0) :
    ∫ u, matrixTensor g (X + unipMatrix F u) ∂unipMeasure β ψ =
      tensorConst β ψ g * leviTensor β (fun s => g s.1) X := by sorry
