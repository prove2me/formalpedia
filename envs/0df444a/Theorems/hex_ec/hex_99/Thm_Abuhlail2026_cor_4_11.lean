-- Prove2me | Theorems.hex_ec.hex_99.Thm_Abuhlail2026_cor_4_11
-- name    : Abuhlail2026.cor_4_11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:00:06.489459+00:00
-- url     : https://prove2.me/theorems/ec997756-7176-5b52-b81e-d72ec395f290
-- title:
--   Corollary 4.11: minimal strongly irreducible ideals in unital demirings
-- statement:
--   In a unital demiring every proper (subtractive) ideal $I$ lies in an ideal that is minimal among the strongly irreducible (strongly k-irreducible) ideals containing $I$.
-- source:
--   J. Abuhlail, On the Exchange Principle for Semirings, arXiv:2612.11527v1 (2026), Corollary 4.11

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

namespace Abuhlail2026

theorem cor_4_11 {S : Type*} (R : Demiring S) (hu : R.IsUnital) :
    (∀ I, R.IsIdeal I → I ≠ Set.univ → ∃ P, I ⊆ P ∧ R.IsStronglyIrreducible P ∧
      ∀ Q, I ⊆ Q → R.IsStronglyIrreducible Q → Q ⊆ P → Q = P) ∧
    (∀ I, R.IsKIdeal I → I ≠ Set.univ → ∃ P, I ⊆ P ∧ R.IsStronglyKIrreducible P ∧
      ∀ Q, I ⊆ Q → R.IsStronglyKIrreducible Q → Q ⊆ P → Q = P) := by sorry

end Abuhlail2026
