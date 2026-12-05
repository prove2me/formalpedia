-- Prove2me | Theorems.hex_dc.hex_24.Thm_WeilConjectures_CurveTrace_Nonreduced_quot_ker
-- name    : WeilConjectures.CurveTrace.Nonreduced.quot_ker
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:05.645501+00:00
-- url     : https://prove2.me/theorems/dc24a814-bd45-5c57-94b3-b4b489203511
-- title:
--   The ideal of a closed immersion identified with $\operatorname{Spec}R/I$ is $I$
-- statement:
--   Let $R$ be a ring, $I\subset R$ an ideal and $\varepsilon:X'\cong\operatorname{Spec}(R/I)$. The kernel of the map on global sections $R\to\Gamma(X',\mathcal O)$ induced by $X'\cong\operatorname{Spec}(R/I)\to\operatorname{Spec}R$ is $I$.
-- source:
--   Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.8.2 (tag 01IH), p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u

theorem WeilConjectures.CurveTrace.Nonreduced.quot_ker {R : Type u} [CommRing R] {X' : Scheme.{u}} (I : Ideal R)
    (ε : X' ≅ Spec (CommRingCat.of (R ⧸ I))) :
    RingHom.ker (((ε.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) = I := by sorry
