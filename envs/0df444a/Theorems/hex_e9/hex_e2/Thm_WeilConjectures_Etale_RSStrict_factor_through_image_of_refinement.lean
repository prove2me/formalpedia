-- Prove2me | Theorems.hex_e9.hex_e2.Thm_WeilConjectures_Etale_RSStrict_factor_through_image_of_refinement
-- name    : WeilConjectures.Etale.RSStrict.factor_through_image_of_refinement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:16.579933+00:00
-- url     : https://prove2.me/theorems/e9e25167-2d1f-5613-96be-54622596272b
-- title:
--   A factorization through the image transfers to a refinement
-- statement:
--   In an abelian category let $f=g\circ h$ with $h:P\to Q$, $g:Q\to M$, and $\tau:M\to A$. If $\operatorname{im}(g)\hookrightarrow M\xrightarrow{\tau}A$ is an isomorphism and $\tau\circ f$ is an epimorphism, then $\operatorname{im}(f)\hookrightarrow M\xrightarrow{\tau}A$ is an isomorphism and there is a monomorphism $\beta:A\to M$ with $\beta\circ\tau\circ f=f$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

theorem WeilConjectures.Etale.RSStrict.factor_through_image_of_refinement {C : Type*} [Category* C] [Abelian C]
    {P Q M A : C} (f : P ⟶ M) (g : Q ⟶ M) (h : P ⟶ Q) (w : h ≫ g = f)
    (τ : M ⟶ A) [IsIso (Limits.image.ι g ≫ τ)] [Epi (f ≫ τ)] :
    IsIso (Limits.image.ι f ≫ τ) ∧ ∃ β : A ⟶ M, Mono β ∧ (f ≫ τ) ≫ β = f := by sorry
