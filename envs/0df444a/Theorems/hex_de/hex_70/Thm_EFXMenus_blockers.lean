-- Prove2me | Theorems.hex_de.hex_70.Thm_EFXMenus_blockers
-- name    : EFXMenus.blockers
-- status  : Open
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T09:38:20.499581+00:00
-- url     : https://prove2.me/theorems/de701212-b101-516b-93ea-72e014d7d331
-- title:
--   Proposition 4. Exactly 20,325 nonuniform roots
-- statement:
--   Among pairs of ten-bit masks with the first at least the second, exactly 20,325 roots fail uniformity. Each of them admits strictly positive additive weights for agent 4 that defeat every proposed common allocation somewhere in the root.
-- source:
--   EFX for four agents and up to ten goods with two bivalued agents, Section 4, Proposition 4

import Definitions.hex_c7.hex_cb.Def_EFXMenusModel
open EFXMenus

theorem EFXMenus.blockers :
    ∃ B : Finset (Fin 1024 × Fin 1024), B.card = 20325 ∧
      (∀ p, p ∈ B ↔ p.2 ≤ p.1 ∧ ¬ Uniform p) ∧
      ∀ p ∈ B, ∃ v : Row 10, (∀ g, 0 < v g) ∧
        ∀ A, ∃ w, Root p w ∧ ¬ Works A w (Add v) := by sorry
