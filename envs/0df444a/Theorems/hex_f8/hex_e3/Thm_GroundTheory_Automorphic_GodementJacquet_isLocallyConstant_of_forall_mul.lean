-- Prove2me | Theorems.hex_f8.hex_e3.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_of_forall_mul
-- name    : GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_of_forall_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:31:20.877119+00:00
-- url     : https://prove2.me/theorems/f8e33e14-8242-5e20-a6a2-d06c0bd6ec73
-- title:
--   Godement Jacquet: is Locally Constant of forall mul
-- statement:
--   The Godement Jacquet construction uses the is Locally Constant of forall mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L234-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L234-L246

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_of_forall_mul {X : Type*} {f : levi F n β → X}
    (h : ∀ m, ∃ V : Subgroup (levi F n β), IsOpen (V : Set (levi F n β)) ∧ ∀ k ∈ V, f (m * k) = f m) :
    IsLocallyConstant f := by sorry
