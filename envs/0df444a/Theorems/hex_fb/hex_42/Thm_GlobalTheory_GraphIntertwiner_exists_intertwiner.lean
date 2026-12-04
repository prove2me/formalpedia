-- Prove2me | Theorems.hex_fb.hex_42.Thm_GlobalTheory_GraphIntertwiner_exists_intertwiner
-- name    : GlobalTheory.GraphIntertwiner.exists_intertwiner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:03:25.890815+00:00
-- url     : https://prove2.me/theorems/fb427de3-2ff6-55f1-aec5-273e5fe64b81
-- title:
--   Graph Intertwiner: exists intertwiner
-- statement:
--   The Graph Intertwiner construction uses the exists intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntertwinerNonzeroOnGeneratingSet.lean#L157-L169

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerNonzeroOnGeneratingSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GraphIntertwiner

theorem GlobalTheory.GraphIntertwiner.exists_intertwiner : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)), IsURepOn (UJset ε) ρ → IsIrredOn (UJset ε) ρ → IsURepOn (UJset ε) π → ∀ (T : H →ₗ[ℂ] V) (Y₀ : Set H) (y₀ a₀ : H), y₀ ∈ Y₀ → T y₀ ≠ 0 → (∀ y ∈ Y₀, ∀ g ∈ UJset ε, ⟪a₀, ρ g y⟫_ℂ = ⟪T y₀, π g (T y)⟫_ℂ) → ∃ B : H →L[ℂ] V, B ≠ 0 ∧ ∀ g ∈ UJset ε, ∀ x, B (ρ g x) = π g (B x) := by sorry
