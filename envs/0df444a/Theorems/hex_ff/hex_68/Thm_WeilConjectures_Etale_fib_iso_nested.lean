-- Prove2me | Theorems.hex_ff.hex_68.Thm_WeilConjectures_Etale_fib_iso_nested
-- name    : WeilConjectures.Etale.fib_iso_nested
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:32:20.061688+00:00
-- url     : https://prove2.me/theorems/ff684aec-fc05-5136-a419-9e499a19eaed
-- title:
--   Geometric fibres of nested fibre products
-- statement:
--   Let $f:P\to S$, $a:W\to P$, $J:V\to W$, $g:U\to V$, $v:\operatorname{Spec}O\to S$, $t:\operatorname{Spec}\Omega\to\operatorname{Spec}O$ with $\Omega$ a field. Let $Y'=V\times_S\operatorname{Spec}O$ (along $f\circ a\circ J$ and $v$) with projection $q$, and $U'=U\times_VY'$ with projection $k$ to $Y'$. Then the geometric fibre of $q$ at $t$ is isomorphic to $V\times_W(W\times_P(P\times_S\operatorname{Spec}\Omega))$, the geometric fibre of $q\circ k$ to $U\times_V(\dots)$, and these isomorphisms are compatible with the map of fibres induced by $k$ and the projection from $U\times_V(\dots)$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Section 6 (Fibre products), pasting of cartesian squares, p. 9–10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.PoincareDuality.AcycLocal (fib fibMap)

theorem WeilConjectures.Etale.fib_iso_nested {Ω O : Type} [Field Ω] [CommRing O]
    {P S W V U Y' U' : Scheme.{0}} (f : P ⟶ S) (a : W ⟶ P) (J : V ⟶ W) (g : U ⟶ V)
    (v : Spec (.of O) ⟶ S) (t : Spec (.of Ω) ⟶ Spec (.of O)) (q : Y' ⟶ Spec (.of O)) (w : Y' ⟶ V)
    (hw : IsPullback w q (J ≫ a ≫ f) v) (k : U' ⟶ Y') (x : U' ⟶ U) (hx : IsPullback x k g w) :
    ∃ (e₁ : fib t q ≅ pullback J (pullback.fst a (pullback.fst f (t ≫ v))))
      (e₂ : fib t (k ≫ q) ≅ pullback g (pullback.fst J (pullback.fst a (pullback.fst f (t ≫ v))))),
      e₂.hom ≫ pullback.snd g (pullback.fst J (pullback.fst a (pullback.fst f (t ≫ v)))) =
        fibMap t q k ≫ e₁.hom := by sorry
