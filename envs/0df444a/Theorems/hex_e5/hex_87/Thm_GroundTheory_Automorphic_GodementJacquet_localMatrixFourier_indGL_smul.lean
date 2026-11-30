-- Prove2me | Theorems.hex_e5.hex_87.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_indGL_smul
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_indGL_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:40.36813+00:00
-- url     : https://prove2.me/theorems/e5874840-6d7e-5fec-8a7f-8a4be2ffdc78
-- title:
--   Godement Jacquet: local Matrix Fourier ind GL smul
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier ind GL smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L182-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L182-L197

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
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_indGL_smul {ψ : AddChar F Circle} (K : Set (GL (Fin m) F))
    (x : GL (Fin m) F) (W : Matrix (Fin m) (Fin m) F) :
    localMatrixFourier ψ (indGL (x • K)) W =
      detPow x (m : ℂ) * localMatrixFourier ψ (indGL K) (W * (x : Matrix (Fin m) (Fin m) F)) := by sorry
