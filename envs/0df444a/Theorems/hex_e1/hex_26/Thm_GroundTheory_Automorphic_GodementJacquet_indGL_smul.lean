-- Prove2me | Theorems.hex_e1.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_smul
-- name    : GroundTheory.Automorphic.GodementJacquet.indGL_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:27:45.19329+00:00
-- url     : https://prove2.me/theorems/e1266ce8-6a5a-47bb-ac69-632451b2603e
-- title:
--   Godement Jacquet: ind GL smul
-- statement:
--   The Godement Jacquet construction uses the ind GL smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L74-L85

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

theorem GroundTheory.Automorphic.GodementJacquet.indGL_smul (x : GL (Fin m) F) (S : Set (GL (Fin m) F)) (X : Matrix (Fin m) (Fin m) F) :
    indGL (x • S) X = indGL S (((x⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * X) := by sorry
