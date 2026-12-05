-- Prove2me | Theorems.hex_df.hex_46.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_Gamma_higherGlobalSection
-- name    : WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_higherGlobalSection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T08:14:37.430319+00:00
-- url     : https://prove2.me/theorems/df462126-8769-5fa9-8652-8104e3edf7f9
-- title:
--   Composition with a finite pushforward on global classes
-- statement:
--   For $p:P\to Q$ finite and $q:Q\to S$, with an injective resolution $R$ of $F$ on $P$: the comparison of $R^2(q\circ p)_*$ with $R^2q_*\circ p_*$ is compatible with the global classes of $H^2(P,F)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_6b.hex_8e.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaGlobalSection

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)

universe u v w
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteGammaGlobalSection

theorem WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_higherGlobalSection
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (z : F.H 2) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let δ := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 2).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 2).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap δ.hom 2 ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    Γ.hom.app (op (topEtale S))
      ((higherDirectImageIsoHomology (p ≫ q) R 1).hom.hom.app (op (topEtale S))
        (higherGlobalSection (p ≫ q) 2 (extPrecompIso eP F 2 z))) =
    (higherDirectImageIsoHomology q J 1).hom.hom.app (op (topEtale S))
      (higherGlobalSection q 2
        (extPrecompIso eQ (Pp.obj F) 2 ((HFiniteEquiv p F 2).symm z))) := by sorry
