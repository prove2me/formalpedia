-- Prove2me | Theorems.hex_e6.hex_6c.Thm_EFXMenus_menuCriterion
-- name    : EFXMenus.menuCriterion
-- status  : Proved
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T09:37:50.486693+00:00
-- url     : https://prove2.me/theorems/e66cf490-06fa-5d54-83b9-be6f68466c3f
-- title:
--   Lemma 2. Characterization by a closed menu
-- statement:
--   For any finite family of candidate allocations, a nonempty closed subfamily exists exactly when every monotone fourth valuation passes all its deletion tests at some candidate. The family may be restricted in advance. This formulation isolates the fourth agent’s tests.
-- source:
--   EFX for four agents and up to ten goods with two bivalued agents, Section 2, Lemma 2

import Definitions.hex_c7.hex_cb.Def_EFXMenusModel
open EFXMenus

theorem EFXMenus.menuCriterion {m : ℕ} (R : Finset (Allocation m)) :
    (∃ S ⊆ R, Closed S) ↔
    ∀ u : Bundle m → ℝ, Monotone u → ∃ A ∈ R, Test A 3 u := by sorry
