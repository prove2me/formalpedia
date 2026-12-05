-- Prove2me | Theorems.hex_e8.hex_08.Thm_WeilConjectures_Etale_pbAux3
-- name    : WeilConjectures.Etale.pbAux3
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:06.489541+00:00
-- url     : https://prove2.me/theorems/e8086c43-550b-5d59-8026-4d0644fed2d4
-- title:
--   Pullback identity for iterated fibre products (third form)
-- statement:
--   In the same situation, composing $l$ with the canonical isomorphism and the second projection to $T$ gives the second projection of $l$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.pbAux3 {X Y T : Scheme.{u}} (f : X ⟶ Y) (π : T ⟶ X) (l : T ⟶ pullback f (π ≫ f)) :
    l ≫ (pullbackLeftPullbackSndIso f f π).inv ≫ pullback.snd (pullback.snd f f) π =
      l ≫ pullback.snd f (π ≫ f) := by sorry
