-- Prove2me | Theorems.hex_ec.hex_e4.Thm_WeilConjectures_Etale_nativeFinite_Gamma_eq_homologyMap_deg
-- name    : WeilConjectures.Etale.nativeFinite_Gamma_eq_homologyMap_deg
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:56:56.904747+00:00
-- url     : https://prove2.me/theorems/ece4772c-c862-508d-a9fe-fcc56342e6a6
-- title:
--   $\Gamma$ as a map on cohomology in degree $k$
-- statement:
--   For finite $p$, $F$ with injective resolution $R$ and $k$, $\Gamma$ in degree $k$ is the map induced on cohomology by the comparison of $q_*p_*R$ with $q_*J$ for a resolution $J$ of $p_*F$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.4, p. 215; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_66.hex_e2.Def_WeilConjectures_Etale_NativeFiniteGammaEqHomologyMapDegDefs

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaHomology

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.nativeFinite_Gamma_eq_homologyMap_deg
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (k : ℕ) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H k).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G k).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom k ≫ tG.hom
    let m : (H.mapHomologicalComplex (.up ℕ)).obj R.cocomplex ⟶
        (G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex :=
      (NatTrans.mapHomologicalComplex (smallEtalePushforwardComp p q).inv (.up ℕ)).app R.cocomplex
    Γ = homologyMap m k := by sorry
