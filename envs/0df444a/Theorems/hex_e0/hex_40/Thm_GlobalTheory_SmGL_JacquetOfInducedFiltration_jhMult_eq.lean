-- Prove2me | Theorems.hex_e0.hex_40.Thm_GlobalTheory_SmGL_JacquetOfInducedFiltration_jhMult_eq
-- name    : GlobalTheory.SmGL.JacquetOfInducedFiltration.jhMult_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:13:12.828192+00:00
-- url     : https://prove2.me/theorems/e040588b-c325-5532-be3c-9b48af153974
-- title:
--   Jacquet Of Induced Filtration: jh Mult eq
-- statement:
--   The Jacquet Of Induced Filtration construction uses the jh Mult eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean#L236-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean#L236-L247

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β n : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype n]
  [DecidableEq n] {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]

theorem GlobalTheory.SmGL.JacquetOfInducedFiltration.jhMult_eq (h : JacquetOfInducedFiltration k)
    [Fintype (SizeMatrix m m')] (e : (Σ i, m i) ≃ n) (e' : (Σ j, m' j) ≃ n)
    {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (Levi k m) W} (hρ : IsSmooth ρ)
    (f : ∀ (b : SizeMatrix m m') i, (Σ j, Fin (b.1 i j)) ≃ m i)
    (g : ∀ (b : SizeMatrix m m') j, (Σ i, Fin (b.1 i j)) ≃ m' j)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ (Levi k m') Y}
    (hτ : τ.IsIrreducible) :
    jhMult τ (jac e' (parInd e ρ)) = ∑ b, jhMult τ (cellFunctor (f b) (g b) ρ) := by sorry
