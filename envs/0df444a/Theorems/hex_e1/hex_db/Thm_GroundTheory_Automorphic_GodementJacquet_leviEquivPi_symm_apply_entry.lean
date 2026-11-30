-- Prove2me | Theorems.hex_e1.hex_db.Thm_GroundTheory_Automorphic_GodementJacquet_leviEquivPi_symm_apply_entry
-- name    : GroundTheory.Automorphic.GodementJacquet.leviEquivPi_symm_apply_entry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:01:23.762342+00:00
-- url     : https://prove2.me/theorems/e1db1f5e-b62e-4dc0-b4d2-aad2ce5569d0
-- title:
--   Godement Jacquet: levi Equiv Pi symm apply entry
-- statement:
--   The Godement Jacquet construction uses the levi Equiv Pi symm apply entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELevi.lean#L124-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELevi.lean#L124-L128

import Mathlib
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_cc.hex_d3.Def_GroundTheory_AutomorphicForms_GL2_GJFELevi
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
open Matrix GLnLocal MeasureTheory Measure Parabolic
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.leviEquivPi_symm_apply_entry (x : ∀ a : Set.range β, GL (Fin (blockSize β a)) F)
    (a : Set.range β) (k l : Fin (blockSize β a)) :
    (((leviEquivPi F β).symm x : levi F n β) : GL (Fin n) F) (fiberFin β a k).1
      (fiberFin β a l).1 = ((x a : GL (Fin (blockSize β a)) F) : Matrix _ _ F) k l := by sorry
