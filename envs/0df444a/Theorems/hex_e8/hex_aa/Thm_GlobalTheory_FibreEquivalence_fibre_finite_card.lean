-- Prove2me | Theorems.hex_e8.hex_aa.Thm_GlobalTheory_FibreEquivalence_fibre_finite_card
-- name    : GlobalTheory.FibreEquivalence.fibre_finite_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:57:47.860074+00:00
-- url     : https://prove2.me/theorems/e8aa7648-0ad3-572a-8285-a613186ae4ec
-- title:
--   Fibre Equivalence: fibre finite card
-- statement:
--   The Fibre Equivalence construction uses the fibre finite card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreFiniteCard.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreFiniteCard.lean#L26-L31

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FibreEquivalence

theorem GlobalTheory.FibreEquivalence.fibre_finite_card : ∀ {H : Type} [inst : Group H] (D C : Subgroup H) (h : D ≤ C), Subgroup.relIndex D C ≠ (0 : ℕ) → ∀ (z : H ⧸ C), Finite { y : H ⧸ D // Subgroup.quotientMapOfLE h y = z } ∧ Nat.card { y : H ⧸ D // Subgroup.quotientMapOfLE h y = z } = Subgroup.relIndex D C := by sorry
