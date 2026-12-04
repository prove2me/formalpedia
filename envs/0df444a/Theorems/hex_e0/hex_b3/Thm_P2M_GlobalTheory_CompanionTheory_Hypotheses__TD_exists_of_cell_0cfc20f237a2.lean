-- Prove2me | Theorems.hex_e0.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_of_cell_0cfc20f237a2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_of_cell_0cfc20f237a2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:44:39.584657+00:00
-- url     : https://prove2.me/theorems/e0b3f847-06f7-59be-8753-34b6d37c60ed
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD exists of cell 0cfc20f237a2: P2 M Global Theory Companion Theory Hypotheses  TD exists of cell 0cfc20f237a2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD exists of cell 0cfc20f237a2 construction uses the P2 M Global Theory Companion Theory Hypotheses  TD exists of cell 0cfc20f237a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L119-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSubquotientCompMulSingle.lean#L119-L135

import Mathlib
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
open GlobalTheory.DiagCell
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_of_cell_0cfc20f237a2 (h' : CellSemisimplification k) {α β : Type} [Fintype α] [LinearOrder α] [Fintype β]
    [LinearOrder β] {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {m' : β → Type}
    [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)] {b : α → β → ℕ}
    (f : ∀ i, (Σ j, Fin (b i j)) ≃ m i) (g : ∀ j, (Σ i, Fin (b i j)) ≃ m' j)
    {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {ρ : ∀ i, Representation ℂ (GL (m i) k) (X i)} (hρ : ∀ i, IsSmooth (ρ i)) (hl : ∀ i, HasFiniteLength (ρ i))
    {τ : Representation ℂ (Levi k m') Y} (hτ : τ.IsIrreducible) (hτs : IsSmooth τ)
    (h0 : jhMult τ (cellFunctor f g (piTensor ρ)) ≠ 0) :
    ∃ s : ∀ i j, IrrRep (GL (Fin (b i j)) k),
      (∀ i, IsSubquotient (piTensor fun j => (s i j).ρ) (jac (f i) (ρ i))) ∧
        IsSubquotient τ (piTensor fun j => multiProd (g j) fun i => (s i j).ρ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«exists_of_cell» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_of_cell_0cfc20f237a2
