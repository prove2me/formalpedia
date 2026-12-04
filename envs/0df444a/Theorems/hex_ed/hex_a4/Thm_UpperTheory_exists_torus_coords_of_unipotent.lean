-- Prove2me | Theorems.hex_ed.hex_a4.Thm_UpperTheory_exists_torus_coords_of_unipotent
-- name    : UpperTheory.exists_torus_coords_of_unipotent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:41:09.423653+00:00
-- url     : https://prove2.me/theorems/eda4de89-384e-54c1-b9f4-8842c11ce0f8
-- title:
--   Upper Theory: exists torus coords of unipotent
-- statement:
--   The Upper Theory construction uses the exists torus coords of unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsTorusCoordsOfUnipotent.lean#L84-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsTorusCoordsOfUnipotent.lean#L84-L144

import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_0d.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTorusCoordsOfUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3

theorem UpperTheory.exists_torus_coords_of_unipotent :
    ∀ {G B : Type} [Group G] [CommRing B] {η : G →* ℤˣ} (h : B), 2 * h = 1 → ∀ u : G →* GG 3 B, HasMult η u → (∀ g a b, wt a b < 0 → (u g).mat a b = 0) → ∃ (T : Tor η B) (β : G → B × B) (γ : G → B), T.Coord h β γ u ∧ (∀ g g', β (g * g') = β g + T.M1 g (β g')) ∧ T.IsGam h β γ := by sorry
