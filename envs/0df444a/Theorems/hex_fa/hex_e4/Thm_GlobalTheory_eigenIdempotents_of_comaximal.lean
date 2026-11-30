-- Prove2me | Theorems.hex_fa.hex_e4.Thm_GlobalTheory_eigenIdempotents_of_comaximal
-- name    : GlobalTheory.eigenIdempotents_of_comaximal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:25.636395+00:00
-- url     : https://prove2.me/theorems/fae46bc9-7048-5b15-878a-1afb4d9401a7
-- title:
--   Global Theory: eigen Idempotents of comaximal
-- statement:
--   The Global Theory construction uses the eigen Idempotents of comaximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIdempotentsOfComaximal.lean#L6-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIdempotentsOfComaximal.lean#L6-L67

import Mathlib
import Definitions.hex_7e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIdempotentsOfComaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open GlobalTheory

theorem GlobalTheory.eigenIdempotents_of_comaximal
    {C : Type} [CommRing C] {A : Type} [CommRing A] {W : Type u} [AddCommGroup W] [Module C W]
    (σ : A →+* Module.End C W) (a : ℕ) (χ : Fin a → A →+* C) :
    (∀ i j, i ≠ j → Ideal.span (Set.range fun x => χ i x - χ j x) = ⊤) →
    ∃ e : Fin a → Module.End C W,
      (∀ i (T : Module.End C W), (∀ c, T * σ c = σ c * T) → T * e i = e i * T) ∧
      (∀ i w, (∀ c, σ c w = χ i c • w) → e i w = w) ∧
      (∀ i j w, j ≠ i → (∀ c, σ c w = χ j c • w) → e i w = 0) := by sorry
