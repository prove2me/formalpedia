-- Prove2me | Theorems.hex_ed.hex_38.Thm_WeilConjectures_Etale_preimage_preimage_eq
-- name    : WeilConjectures.Etale.preimage_preimage_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:06.716908+00:00
-- url     : https://prove2.me/theorems/ed3843f6-aae0-56eb-b10a-2544455a2016
-- title:
--   Preimages along equal composites
-- statement:
--   If $f\circ g=f'\circ g'$ (as maps $X\to Z$), then $f^{-1}g^{-1}W=f'^{-1}g'^{-1}W$ for every open $W\subseteq Z$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

theorem WeilConjectures.Etale.preimage_preimage_eq {X Y Y' Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y')
    (g' : Y' ⟶ Z) (h : f ≫ g = f' ≫ g') (W : Z.Opens) : f ⁻¹ᵁ g ⁻¹ᵁ W = f' ⁻¹ᵁ g' ⁻¹ᵁ W := by sorry
