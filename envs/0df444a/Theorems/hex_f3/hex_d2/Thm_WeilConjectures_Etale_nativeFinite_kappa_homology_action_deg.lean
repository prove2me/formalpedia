-- Prove2me | Theorems.hex_f3.hex_d2.Thm_WeilConjectures_Etale_nativeFinite_kappa_homology_action_deg
-- name    : WeilConjectures.Etale.nativeFinite_kappa_homology_action_deg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:21.075167+00:00
-- url     : https://prove2.me/theorems/f3d2f911-3710-53a1-b3e0-1f9892d74db9
-- title:
--   Action of $\kappa$ on cohomology in degree $n$
-- statement:
--   For finite $p$, $F$ with injective resolution $R$ and $n$, $\kappa$ read in degree $n$ through the chosen resolutions is the map induced on cohomology by the comparison of resolutions.
--   For finite $p:P\to Q$ and $q:Q\to S$, $\kappa$ is the composite $R(qp)_*F\cong Rq_*Rp_*F\cong Rq_*p_*F$ read in cohomology through chosen injective resolutions.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_8a.hex_3d.Def_WeilConjectures_Etale_NativeFiniteKappaHomologyActionDegDefs

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.nativeFinite_kappa_homology_action_deg
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((n + 1 : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H (n + 1)).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G (n + 1)).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom ((n + 1 : ℕ) : ℤ) ≫ tG.hom
    let a := rightDerivedPlusReadNatIso H (n + 1) ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) (n + 1)).symm
    let b := rightDerivedPlusReadNatIso G (n + 1) ≪≫
      (higherDirectImageRightDerivedNatIso q (n + 1)).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    κ ≫ (higherDirectImageIsoHomology q J n).hom =
      (higherDirectImageIsoHomology (p ≫ q) R n).hom ≫ Γ := by sorry
