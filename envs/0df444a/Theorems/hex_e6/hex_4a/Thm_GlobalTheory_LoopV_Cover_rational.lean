-- Prove2me | Theorems.hex_e6.hex_4a.Thm_GlobalTheory_LoopV_Cover_rational
-- name    : GlobalTheory.LoopV.Cover.rational
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:39:53.335225+00:00
-- url     : https://prove2.me/theorems/e64aec4a-b700-57de-8de5-1f78ae5a3ef6
-- title:
--   Cover: rational
-- statement:
--   The Cover construction uses the rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L283-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L283-L369

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {A : Type} [Ring A] [Algebra ℝ A] (M : ℕ → Submodule ℝ A) (hanti : Antitone M)
  (hmul : ∀ i j x y, x ∈ M i → y ∈ M j → x * y ∈ M (i + j + 1))
include hanti hmul

theorem GlobalTheory.LoopV.Cover.rational (n : ℕ) (hn : M n = ⊥)
    (hgen : ∀ k, M (k + 1) ≤ Submodule.span ℝ {z | ∃ x ∈ M 0, ∃ y ∈ M k, z = x * y - y * x})
    (e : A → A) (he0 : e 0 = 1)
    (he : ∀ j x y, x ∈ M 0 → y ∈ M 0 → x - y ∈ M j → e x - e y - (x - y) ∈ M (j + 1))
    (Λ : Submodule ℤ A) (hΛ : ∀ x ∈ Λ, x ∈ M 0) (hsp : M 0 ≤ Submodule.span ℝ (Λ : Set A))
    (hgr : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z ∈ Λ, e x * e y = e z) (k : ℕ) :
    M k ≤ Submodule.span ℝ {x | x ∈ Λ ∧ x ∈ M k} := by sorry
