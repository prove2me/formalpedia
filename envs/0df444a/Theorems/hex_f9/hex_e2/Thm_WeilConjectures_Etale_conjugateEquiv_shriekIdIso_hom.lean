-- Prove2me | Theorems.hex_f9.hex_e2.Thm_WeilConjectures_Etale_conjugateEquiv_shriekIdIso_hom
-- name    : WeilConjectures.Etale.conjugateEquiv_shriekIdIso_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:42.991468+00:00
-- url     : https://prove2.me/theorems/f9e28216-6263-5273-89af-685adf22ed2d
-- title:
--   The identification $1_!\cong\mathrm{id}$ is conjugate to $1^*\cong\mathrm{id}$
-- statement:
--   For a scheme $X$, the conjugate of $1_{X!}\cong\mathrm{id}$, along the identity adjunction and $1_{X!}\dashv1_X^*$, is the inverse of $1_X^*\cong\mathrm{id}$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.conjugateEquiv_shriekIdIso_hom (X : Scheme.{0}) :
    conjugateEquiv Adjunction.id (shriekAdj (𝟙 X)) (shriekIdIso X).hom = (restrIdIso X).inv := by sorry
