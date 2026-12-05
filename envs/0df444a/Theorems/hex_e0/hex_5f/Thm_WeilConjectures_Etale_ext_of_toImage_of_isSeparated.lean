-- Prove2me | Theorems.hex_e0.hex_5f.Thm_WeilConjectures_Etale_ext_of_toImage_of_isSeparated
-- name    : WeilConjectures.Etale.ext_of_toImage_of_isSeparated
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:26.216636+00:00
-- url     : https://prove2.me/theorems/e05f4d89-b45c-566b-a9b7-a5eccd1d2ec5
-- title:
--   Morphisms out of a scheme-theoretic image agreeing on the source and over a separated target are equal
-- statement:
--   Let $i:X\to Y$ be quasi-compact, $\operatorname{im}(i)$ its scheme-theoretic image with $i':X\to\operatorname{im}(i)$, $s:Z\to W$ separated, and $f,g:\operatorname{im}(i)\to Z$ with $s f=s g$ and $f i'=g i'$. Then $f=g$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.7.10 (tag 01RH), p. 13; Stacks Project, chapter Schemes (chapter PDF compiled 2026-07-14), Lemma 26.21.5 (tag 01KM), p. 40. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.ext_of_toImage_of_isSeparated {X Y Z W : Scheme.{0}} (i : X ⟶ Y) [QuasiCompact i]
    {f g : i.image ⟶ Z} (s : Z ⟶ W) [IsSeparated s] (hs : f ≫ s = g ≫ s)
    (h : i.toImage ≫ f = i.toImage ≫ g) : f = g := by sorry
