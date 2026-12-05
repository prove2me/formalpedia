-- Prove2me | Theorems.hex_ea.hex_5e.Thm_WeilConjectures_Homological_derivedSingle_natIso
-- name    : WeilConjectures.Homological.derivedSingle_natIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:32.071548+00:00
-- url     : https://prove2.me/theorems/ea5e3db9-f1ec-5aeb-bf5d-31b1d5775edb
-- title:
--   Single complexes and the derived isomorphism induced by an isomorphism of exact functors
-- statement:
--   For $e:F\cong G$ exact, $n$ and $X$: $D(e)$ at $X[-n]$ followed by $D(G)(X[-n])\cong(GX)[-n]$ equals $D(F)(X[-n])\cong(FX)[-n]$ followed by $e_X[-n]$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

theorem WeilConjectures.Homological.derivedSingle_natIso {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) (n : ℤ) (X : A) :
    (derivedNatIso e).hom.app ((DerivedCategory.singleFunctor A n).obj X) ≫
        (G.mapDerivedCategorySingleFunctor n).hom.app X =
      (F.mapDerivedCategorySingleFunctor n).hom.app X ≫
        (DerivedCategory.singleFunctor B n).map (e.hom.app X) := by sorry
