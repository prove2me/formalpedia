-- Prove2me | Theorems.hex_eb.hex_34.Thm_GlobalTheory_SmGL_StagesTwo_midChar_midProj
-- name    : GlobalTheory.SmGL.StagesTwo.midChar_midProj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:38.140393+00:00
-- url     : https://prove2.me/theorems/eb3416c1-51b6-5c4d-bf2d-1ebda37789b6
-- title:
--   Stages Two: mid Char mid Proj
-- statement:
--   The Stages Two construction uses the mid Char mid Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L222-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InductionInStagesTwoFactorsEquiv.lean#L222-L231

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
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
omit [Fintype n]

theorem GlobalTheory.SmGL.StagesTwo.midChar_midProj {β : Type} [Fintype β] [LinearOrder β] {m' : β → Type} [∀ j, Fintype (m' j)]
    [∀ j, DecidableEq (m' j)] [Fintype n] (h : a ⊕ b ≃ n) (ψ : (Σ j, m' j) ≃ b) (q : mid k h ψ) :
    midChar k ψ (midProj k h ψ q) =
      deltaHalf k (Two a b) (leviProj k (two h) (midIncl k h ψ q)) * deltaHalf k m' (leviProj k ψ (midSnd k h ψ q)) := by sorry
