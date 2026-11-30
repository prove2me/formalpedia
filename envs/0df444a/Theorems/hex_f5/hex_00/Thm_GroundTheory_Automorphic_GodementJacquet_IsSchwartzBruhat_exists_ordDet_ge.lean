-- Prove2me | Theorems.hex_f5.hex_00.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_ordDet_ge
-- name    : GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_ordDet_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:26:06.285415+00:00
-- url     : https://prove2.me/theorems/f500b0a7-3337-4673-993c-528134dc5898
-- title:
--   Is Schwartz Bruhat: exists ord Det ge
-- statement:
--   The Is Schwartz Bruhat construction uses the exists ord Det ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L227-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockConv.lean#L227-L246

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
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
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_ordDet_ge {Φ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) :
    ∃ A : ℕ, ∀ g : GL (Fin m) F, Φ (g : Matrix (Fin m) (Fin m) F) ≠ 0 →
      -((m : ℤ) * A) ≤ ordDet g := by sorry
