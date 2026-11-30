-- Prove2me | Theorems.hex_fa.hex_90.Thm_GroundTheory_Automorphic_GodementJacquet_exists_bounds_ordDet
-- name    : GroundTheory.Automorphic.GodementJacquet.exists_bounds_ordDet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:20:09.139173+00:00
-- url     : https://prove2.me/theorems/fa90f03f-99ad-5b45-a219-50b3031a2a15
-- title:
--   Godement Jacquet: exists bounds ord Det
-- statement:
--   The Godement Jacquet construction uses the exists bounds ord Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L51-L57

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {m : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.exists_bounds_ordDet {C : Set (GL (Fin m) F)} (hC : IsCompact C) :
    ∃ a b : ℤ, ∀ g ∈ C, a ≤ ordDet g ∧ ordDet g ≤ b := by sorry
