-- Prove2me | Theorems.hex_fa.hex_c0.Thm_WeilConjectures_Homological_rightDerivedSingleShiftNat_hom_app
-- name    : WeilConjectures.Homological.rightDerivedSingleShiftNat_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:15.703515+00:00
-- url     : https://prove2.me/theorems/fac0456a-d496-5314-9bcf-e4dd60b2a247
-- title:
--   Components of the one-step shift identification of a right derived functor
-- statement:
--   For an additive $P$, $i,q\in\mathbb Z$ and $N$, the one-step identification is $H^qRP$ of $N[-i]\cong(N[-(i+1)])[1]$, followed by $H^q$ of the shift step `rfShift` and $H^q(X[1])\cong H^{q+1}(X)$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rfShift)
open private WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat from Definitions.hex_35.hex_c8.Def_WeilConjectures_PoincareDuality_TraceFKDerivedSingleNat
local notation "sN" => WeilConjectures.PoincareDuality.TraceFK.rightDerivedSingleShiftNat
variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (P : A ⥤ C) [P.Additive]

theorem WeilConjectures.Homological.rightDerivedSingleShiftNat_hom_app (i q : ℤ) (N : A) :
    (sN P i q).hom.app N =
      (DerivedCategory.Plus.homologyFunctor C q).map (P.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)) ≫
        (DerivedCategory.Plus.homologyFunctor C q).map
          ((rfShift P).app ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
        ((DerivedCategory.Plus.homologyFunctor C 0).shiftIso 1 q (q + 1) (by omega)).hom.app
          (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) := by sorry
