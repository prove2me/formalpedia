-- Prove2me | Theorems.hex_f0.hex_54.Thm_GlobalTheory_ClosableSchur_abstract
-- name    : GlobalTheory.ClosableSchur.abstract
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:46:01.162548+00:00
-- url     : https://prove2.me/theorems/f0541646-3ab7-54a8-8a53-e48be512e41f
-- title:
--   Closable Schur: abstract
-- statement:
--   The Closable Schur construction uses the abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerOfNormEq.lean#L38-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerOfNormEq.lean#L38-L138

import Mathlib
import Definitions.hex_0e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertSchurOfAdjointClosed
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerOfNormEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.ClosableSchur
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.ClosableSchur.abstract {ι K : Type} [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : ι → (H →L[ℂ] H)) (D : Submodule ℂ H) (hn : ∀ i v, ‖ρ i v‖ = ‖v‖)
    (hinv : ∀ i, ∃ j, (∀ v, ρ j (ρ i v) = v) ∧ ∀ v, ρ i (ρ j v) = v)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ i, ∀ v ∈ S, ρ i v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hD : ∀ i, ∀ v ∈ D, ρ i v ∈ D) (J : K →L[ℂ] H) (hJ : Function.Injective J) (s : D → K)
    (hs : DenseRange s) (hJs : ∀ w, J (s w) = w)
    (hsn : ∀ i (w : D), ‖s ⟨ρ i w, hD i w w.2⟩‖ = ‖s w‖) :
    ∃ c : ℝ, ∀ γ : K, ‖J γ‖ ^ 2 = c * ‖γ‖ ^ 2 := by sorry
