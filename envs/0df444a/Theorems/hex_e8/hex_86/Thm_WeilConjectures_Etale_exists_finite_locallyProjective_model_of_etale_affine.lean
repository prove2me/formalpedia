-- Prove2me | Theorems.hex_e8.hex_86.Thm_WeilConjectures_Etale_exists_finite_locallyProjective_model_of_etale_affine
-- name    : WeilConjectures.Etale.exists_finite_locallyProjective_model_of_etale_affine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:36:19.247237+00:00
-- url     : https://prove2.me/theorems/e886d947-c3e4-4e27-981c-a6c32820f338
-- title:
--   An étale map from an affine scheme to an affine base of finite type has a finite locally projective model
-- statement:
--   Let $K$ be a field, $R$ a finitely generated $K$-algebra, $X$ affine and $u:X\to\operatorname{Spec}R$ étale. Then $u$ has a finite model $m$ (open immersion followed by a finite map) with $m.p$ locally projective over $K$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 10.143.6 (tag 00U5), p. 384; Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.45.16 (tag 0B3I, a finite morphism is projective), p. 108; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Theorem 2.14 and its proof, pp. 363–367. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (Model)

theorem WeilConjectures.Etale.exists_finite_locallyProjective_model_of_etale_affine (K : Type) [Field K] (R : Type) [CommRing R]
    [Algebra K R] [Algebra.FiniteType K R] {X : Scheme.{0}} [IsAffine X] (u : X ⟶ Spec (.of R)) [Etale u] :
    ∃ m : Model u, IsFinite m.p ∧ LocallyProjective K m.p := by sorry
