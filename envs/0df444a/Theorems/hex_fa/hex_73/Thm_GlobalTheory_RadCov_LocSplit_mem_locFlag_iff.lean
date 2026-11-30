-- Prove2me | Theorems.hex_fa.hex_73.Thm_GlobalTheory_RadCov_LocSplit_mem_locFlag_iff
-- name    : GlobalTheory.RadCov.LocSplit.mem_locFlag_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:26:33.076158+00:00
-- url     : https://prove2.me/theorems/fa73af10-2411-5e22-ba0b-da6626ab20a9
-- title:
--   Loc Split: mem loc Flag iff
-- statement:
--   The Loc Split construction uses the mem loc Flag iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalBlockFrameLocalSplit.lean#L60-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalBlockFrameLocalSplit.lean#L60-L119

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_2d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBlockFrameLocalSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov GlobalTheory.RadCov.LocSplit

theorem GlobalTheory.RadCov.LocSplit.mem_locFlag_iff {E : Type} [Field E] [NumberField E] {n m : ℕ} {r : ℕ → ℕ}
    {F : ℕ → Submodule (𝓞 E) (Fin n → E)}
    {T : ∀ b, Matrix (Fin n) (Fin (r b)) E} {T' : ∀ b, Matrix (Fin (r b)) (Fin n) E}
    {Λ : ∀ b, Submodule (𝓞 E) (Fin (r b) → E)} (h : Biorth r m T T')
    (hΛ : ∀ b, Submodule.IsLattice E (Λ b))
    (hF : ∀ k y, y ∈ F k ↔ ∀ b, T' b *ᵥ y ∈ Λ b ∧ (k ≤ b → T' b *ᵥ y = 0))
    (φ : E →+* ℂ) {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (k : ℕ) (y : Fin n → ℂ) :
    y ∈ locFlag φ P F k ↔ ∀ b, k ≤ b → ((T' b).map φ * P) *ᵥ y = 0 := by sorry
