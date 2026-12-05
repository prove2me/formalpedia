-- Prove2me | Theorems.hex_fe.hex_70.Thm_WeilConjectures_Etale_restrIsoPullback_comp
-- name    : WeilConjectures.Etale.restrIsoPullback_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:18.28977+00:00
-- url     : https://prove2.me/theorems/fe701de6-41f1-5ede-9ccd-5cacd36252c8
-- title:
--   The identification of restriction with pullback is compatible with composition of open immersions
-- statement:
--   Let $\iota:W\to U$ and $j:U\to P$ be open immersions. The identification of restriction with pullback for $j\circ\iota$ (`restrIsoPullback (ι ≫ j)`) equals the composite of the restriction composition isomorphism (`restrCompIso ι j`), the identification for $j$ restricted along $\iota$, the identification for $\iota$ applied after $j^*$, and the inverse of the pullback composition isomorphism (`smallEtalePullbackComp ι j`).
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65) and Lemma 4.24.9 (tag 0DV0), p. 38; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90 (conjugate transformations of adjoint functors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.restrIsoPullback_comp {W U P : Scheme.{0}} (ι : W ⟶ U) [IsOpenImmersion ι] (j : U ⟶ P)
    [IsOpenImmersion j] :
    (restrIsoPullback (ι ≫ j)).hom =
      (restrCompIso ι j).hom ≫ Functor.whiskerRight (restrIsoPullback j).hom (restr ι) ≫
        Functor.whiskerLeft (smallEtalePullback j) (restrIsoPullback ι).hom ≫ (smallEtalePullbackComp ι j).inv := by sorry
