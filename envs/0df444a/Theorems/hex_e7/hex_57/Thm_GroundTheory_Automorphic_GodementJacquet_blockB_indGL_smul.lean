-- Prove2me | Theorems.hex_e7.hex_57.Thm_GroundTheory_Automorphic_GodementJacquet_blockB_indGL_smul
-- name    : GroundTheory.Automorphic.GodementJacquet.blockB_indGL_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:40.371446+00:00
-- url     : https://prove2.me/theorems/e75765d2-1db6-57b0-bd48-ea4241cddd64
-- title:
--   Godement Jacquet: block B ind GL smul
-- statement:
--   The Godement Jacquet construction uses the block B ind GL smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L320-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L320-L337

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F] [NeZero m]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}

theorem GroundTheory.Automorphic.GodementJacquet.blockB_indGL_smul (μ : Measure (GL (Fin m) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle}
    (K : Set (GL (Fin m) F)) (x : GL (Fin m) F) (w : W) (ℓ : Module.Dual ℂ W) (s : ℂ) :
    blockB μ σ (localMatrixFourier ψ (indGL (x • K))) w ℓ s =
      detPow x s * blockB μ σ (localMatrixFourier ψ (indGL K)) w (ℓ ∘ₗ σ (x, 1)) s := by sorry
