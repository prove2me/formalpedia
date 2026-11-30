-- Prove2me | Theorems.hex_e7.hex_5e.Thm_GroundTheory_Automorphic_GodementJacquet_ord_det_eq_zero_of_integral
-- name    : GroundTheory.Automorphic.GodementJacquet.ord_det_eq_zero_of_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:33:02.220142+00:00
-- url     : https://prove2.me/theorems/e75ef87b-868a-524b-b802-aa7eabb98d5c
-- title:
--   Godement Jacquet: ord det eq zero of integral
-- statement:
--   The Godement Jacquet construction uses the ord det eq zero of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L69-L75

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

theorem GroundTheory.Automorphic.GodementJacquet.ord_det_eq_zero_of_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι F)
    (h₁ : ∀ i j, (g : Matrix ι ι F) i j ∈ 𝒪[F])
    (h₂ : ∀ i j, ((g⁻¹ : GL ι F) : Matrix ι ι F) i j ∈ 𝒪[F]) :
    LocalField.ord (g : Matrix ι ι F).det = 0 := by sorry
