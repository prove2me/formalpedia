-- Prove2me | Theorems.hex_f2.hex_89.Thm_WeilConjectures_Etale_restrBaseChange_hcomp_app
-- name    : WeilConjectures.Etale.restrBaseChange_hcomp_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:16.934334+00:00
-- url     : https://prove2.me/theorems/f2899513-e592-5059-b942-7b2133148f39
-- title:
--   Horizontal pasting of derived restriction base change maps
-- statement:
--   Let $a,a',b,b'$ be étale and consider commutative squares $w_1:a\circ r'=r\circ a'$ and $w_2:b\circ r''=r'\circ b'$, with $w$ the pasted square for $a b$ and $a'b'$. For every $K\in D^+$ of abelian étale sheaves on $X$: the restriction composition isomorphism $(ab)^*\cong b^*a^*$ on $D^+$ (`restrCompPlusIso`) at $Rr_*K$ followed by the base change map of $w$ equals $b^*$ of the base change map of $w_1$, followed by the base change map of $w_2$ at $a'^*K$, followed by $Rr''_*$ of $(a'b')^*\cong b'^*a'^*$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2) (ii), p. 118. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_56.Def_WeilConjectures_Etale_RestrCompPlusIso

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological WeilConjectures.Etale.DerivedPushCocycle
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {X'' X' X Y'' Y' Y : Scheme.{0}} {a' : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {a : Y' ⟶ Y}
  {b' : X'' ⟶ X'} {r'' : X'' ⟶ Y''} {b : Y'' ⟶ Y'}

theorem WeilConjectures.Etale.restrBaseChange_hcomp_app [Etale a'] [Etale a] [Etale b'] [Etale b] (w₁ : a' ≫ r = r' ≫ a)
    (w₂ : b' ≫ r' = r'' ≫ b) (w : (b' ≫ a') ≫ r = r'' ≫ (b ≫ a))
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (restrCompPlusIso b a).hom.app ((derivedPush r).obj K) ≫ (restrBaseChange w).app K =
      (pullPlus (restr b)).map ((restrBaseChange w₁).app K) ≫
        (restrBaseChange w₂).app ((pullPlus (restr a')).obj K) ≫
          (derivedPush r'').map ((restrCompPlusIso b' a').hom.app K) := by sorry
