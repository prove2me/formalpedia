-- Prove2me | Theorems.hex_e4.hex_99.Thm_WeilConjectures_Etale_higherShriekBaseChange_app_eq_derived
-- name    : WeilConjectures.Etale.higherShriekBaseChange_app_eq_derived
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T11:32:00.855512+00:00
-- url     : https://prove2.me/theorems/e4990075-c901-53e8-b3d7-006a2d5d438b
-- title:
--   The base change map for $R^q(j,p)_!$ is the cohomology of the derived base change map
-- statement:
--   Through the identifications $R^q(j,p)_!\cong H^qRp_*j_!$ (`shriekHigherNatIso`) and $v^*H^q\cong H^qv^*$, the base change map $v^*R^q(j,p)_!F\to R^q(j',p')_!u^*F$ is $H^q$ of the derived base change map of $Rp_*$ at $j_!(F[0])$, followed by $Rp'_*$ of $i^*j_!(F[0])\cong j'_!(u^*F)[0]$.
--   `higherShriekBaseChange j p j' p' hJ hP q` is the base change map $v^*R^q(j,p)_!F\to R^q(j',p')_!u^*F$ for cartesian squares $hJ$ (open parts) and $hP$ (proper parts); `higherShriekBaseChangeLevels` is the same map on the levels $\Lambda_\nu$, followed by $u^*\Lambda\cong\Lambda$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2 (5.2.2.1), p. 221; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 21.15.1 (tag 0736), p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5e.hex_85.Def_WeilConjectures_Etale_HigherShriekBaseChangeAppEqDerivedDefs

attribute [local instance] WeilConjectures.Etale.derivedShriekBaseChange_preservesFiniteLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso shriekHigherNatIso)
open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem WeilConjectures.Etale.higherShriekBaseChange_app_eq_derived (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (smallEtalePullback v).map ((shriekHigherNatIso j p q).hom.app F) ≫
        (higherShriekBaseChange j p j' p' hJ hP q).app F =
      (exactPlusHomologyNatIso (smallEtalePullback v) q).inv.app
          ((smallEtalePushforward p).rightDerivedFunctorPlus.obj ((pullPlus (shriek j)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) ≫
        (DerivedCategory.Plus.homologyFunctor _ q).map
          ((derivedBaseChange hP.w).app ((pullPlus (shriek j)).obj
              ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
            (smallEtalePushforward p').rightDerivedFunctorPlus.map
              ((pullPlus (smallEtalePullback i)).map ((exactPlusSingleNatIso (shriek j) 0).hom.app F) ≫
                (exactPlusSingleNatIso (smallEtalePullback i) 0).hom.app ((shriek j).obj F) ≫
                  (DerivedCategory.Plus.singleFunctor _ 0).map
                    ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
                    (exactPlusSingleNatIso (shriek j') 0).inv.app ((smallEtalePullback u).obj F))) ≫
          (shriekHigherNatIso j' p' q).hom.app ((smallEtalePullback u).obj F) := by sorry
