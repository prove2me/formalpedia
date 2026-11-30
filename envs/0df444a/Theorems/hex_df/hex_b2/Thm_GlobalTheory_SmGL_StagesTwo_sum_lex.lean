-- Prove2me | Theorems.hex_df.hex_b2.Thm_GlobalTheory_SmGL_StagesTwo_sum_lex
-- name    : GlobalTheory.SmGL.StagesTwo.sum_lex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:23:36.561416+00:00
-- url     : https://prove2.me/theorems/dfb27c87-bde1-57c9-ab9a-71ac088d0c8d
-- title:
--   Stages Two: sum lex
-- statement:
--   The Stages Two construction uses the sum lex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L110-L112

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]

theorem GlobalTheory.SmGL.StagesTwo.sum_lex {M : Type} [AddCommMonoid M] (f : β₀ ⊕ₗ β₁ → M) :
    ∑ c, f c = ∑ i, f (toLex (Sum.inl i)) + ∑ j, f (toLex (Sum.inr j)) := by sorry
