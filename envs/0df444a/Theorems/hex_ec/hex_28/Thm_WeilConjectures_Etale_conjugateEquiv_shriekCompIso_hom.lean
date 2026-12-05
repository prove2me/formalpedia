-- Prove2me | Theorems.hex_ec.hex_28.Thm_WeilConjectures_Etale_conjugateEquiv_shriekCompIso_hom
-- name    : WeilConjectures.Etale.conjugateEquiv_shriekCompIso_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:41.575757+00:00
-- url     : https://prove2.me/theorems/ec28c7db-2837-51b4-88c8-3329fda6128b
-- title:
--   The composition isomorphism of extensions by zero is conjugate to that of restrictions
-- statement:
--   For an étale $u:X\to T$, the conjugate of $(1u)_!\cong u_!1_!$, along the composite adjunction and $(1u)_!\dashv(1u)^*$, is the inverse of $(1u)^*\cong 1^*u^*$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond); Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.9 (tag 0DV0), p. 38 (the composite of adjoints is adjoint); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.conjugateEquiv_shriekCompIso_hom {X T : Scheme.{0}} (u : X ⟶ T) [Etale u] :
    conjugateEquiv ((shriekAdj (𝟙 X)).comp (shriekAdj u)) (shriekAdj (𝟙 X ≫ u))
      (shriekCompIso (𝟙 X) u).hom = (restrCompIso (𝟙 X) u).inv := by sorry
