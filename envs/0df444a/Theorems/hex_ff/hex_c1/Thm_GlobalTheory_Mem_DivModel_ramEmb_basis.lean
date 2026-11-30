-- Prove2me | Theorems.hex_ff.hex_c1.Thm_GlobalTheory_Mem_DivModel_ramEmb_basis
-- name    : GlobalTheory.Mem.DivModel.ramEmb_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:50.495416+00:00
-- url     : https://prove2.me/theorems/ffc11c98-6a81-5d05-ae23-aae5a093b69b
-- title:
--   Div Model: ram Emb basis
-- statement:
--   The Div Model construction uses the ram Emb basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L318-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L318-L330

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)

theorem GlobalTheory.Mem.DivModel.ramEmb_basis {ι : Type} [Fintype ι] (b : Module.Basis ι LL M.ramSub) :
    LinearIndependent ℂ (fun a => ramEmb M (b a)) ∧ Submodule.span ℂ (Set.range (fun a => ramEmb M (b a))) = ⊤ := by sorry
