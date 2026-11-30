-- Prove2me | Theorems.hex_eb.hex_6a.Thm_GroundTheory_Automorphic_GodementJacquet_indGL_val
-- name    : GroundTheory.Automorphic.GodementJacquet.indGL_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:50.013366+00:00
-- url     : https://prove2.me/theorems/eb6a7506-2d69-51c4-b9c0-67e1d389e2c7
-- title:
--   Godement Jacquet: ind GL val
-- statement:
--   The Godement Jacquet construction uses the ind GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L21-L26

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

theorem GroundTheory.Automorphic.GodementJacquet.indGL_val (S : Set (GL (Fin m) F)) (g : GL (Fin m) F) :
    indGL S (g : Matrix (Fin m) (Fin m) F) = S.indicator (fun _ => (1 : ℂ)) g := by sorry
