-- Prove2me | Theorems.hex_df.hex_9f.Thm_WeilConjectures_Etale_restrBaseChangePlus_eq_mate
-- name    : WeilConjectures.Etale.restrBaseChangePlus_eq_mate
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:48.333327+00:00
-- url     : https://prove2.me/theorems/df9f6a40-30b7-536c-8d91-d8efadf6a55c
-- title:
--   The open restriction base change is the mate of the derived open base change
-- statement:
--   For a cartesian square $h:(u,j',j,i)$ with $j$, $j'$ open immersions, the restriction isomorphism $j'^*i^*\cong u^*j^*$ on $D^+$ is the mate, for $i^*\dashv Ri_*$ and $u^*\dashv Ru_*$, of the derived open base change isomorphism (`derivedPushOpenBaseChangeNatIso`).
--   `shriekBaseChangePlus h` is the base change isomorphism $v_P^*j_!\cong j'_!v_U^*$ on $D^+$ for a cartesian square $h$ over an open immersion $j$, and `restrBaseChangePlus h` the restriction isomorphism $j'^*v_P^*\cong v_U^*j^*$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.10), p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological

open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {U P U' P' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {i : P' ⟶ P} {u : U' ⟶ U}
  {j' : U' ⟶ P'} [IsOpenImmersion j'] (h : IsPullback u j' j i)

theorem WeilConjectures.Etale.restrBaseChangePlus_eq_mate :
    (restrBaseChangePlus h).hom =
      (mateEquiv (derivedPullPushAdjunction i) (derivedPullPushAdjunction u)).symm
        (derivedPushOpenBaseChangeNatIso j' u i j h.flip).hom := by sorry
