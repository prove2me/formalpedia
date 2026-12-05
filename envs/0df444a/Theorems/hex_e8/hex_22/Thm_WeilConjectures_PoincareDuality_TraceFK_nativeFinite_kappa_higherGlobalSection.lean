-- Prove2me | Theorems.hex_e8.hex_22.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_kappa_higherGlobalSection
-- name    : WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_higherGlobalSection
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:34:05.148426+00:00
-- url     : https://prove2.me/theorems/e8229f4e-f1ee-51bc-b569-e7723915ec26
-- title:
--   The derived comparison with a finite pushforward on global classes
-- statement:
--   For $p:P\to Q$ finite and $q:Q\to S$, with an injective resolution $R$ of $F$ on $P$: the derived-category comparison of $R^2(q\circ p)_*$ with $R^2q_*\circ p_*$ is compatible with global classes of $H^2(P,F)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Mathlib
import Definitions.hex_e1.hex_02.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPlusRightDerivedNat
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_higherGlobalSection
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (z : F.H 2) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) 2
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let a := rightDerivedPlusReadNatIso H 2 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 2).symm
    let b := rightDerivedPlusReadNatIso G 2 ≪≫
      (higherDirectImageRightDerivedNatIso q 2).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    κ.hom.app (op (topEtale S))
      (higherGlobalSection (p ≫ q) 2 (extPrecompIso eP F 2 z)) =
    higherGlobalSection q 2
      (extPrecompIso eQ (Pp.obj F) 2 ((HFiniteEquiv p F 2).symm z)) := by sorry
