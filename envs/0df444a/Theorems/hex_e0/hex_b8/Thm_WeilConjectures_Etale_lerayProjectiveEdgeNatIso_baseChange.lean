-- Prove2me | Theorems.hex_e0.hex_b8.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_baseChange
-- name    : WeilConjectures.Etale.lerayProjectiveEdgeNatIso_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:52:19.259015+00:00
-- url     : https://prove2.me/theorems/e0b8fe35-d85d-5718-96f1-90e984509921
-- title:
--   The top-degree Leray edge isomorphism commutes with base change
-- statement:
--   For models $(j,p)$, $(k,q)$, $(i,r)$ and their base changes, the edge isomorphism `lerayProjectiveEdgeNatIso` read in degree $e+2d$ after $\beta_{j,p}$ equals, on the other side, $H^e$ of $\beta_{i,r}$ followed by the pulled-back top reading.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.4 and its proof, pp. 222–224, Lemma 5.2.3, p. 222, and 3.3.2, p. 195; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
import Definitions.hex_53.hex_15.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy4
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Mathlib
import Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
import Definitions.hex_ad.hex_1d.Def_WeilConjectures_HigherDirectImage_CurveGenusHeavy
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
import Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
import Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
import Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
import Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
import Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
import Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
import Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
import Definitions.hex_89.hex_44.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
import Definitions.hex_f4.hex_d1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColimHeavy
import Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
import Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
import Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
import Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
import Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
import Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
import Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
import Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
import Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
import Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
import Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
import Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
import Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
import Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
import Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
import Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
import Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
import Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
import Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
import Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
import Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
import Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
import Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
import Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
import Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
import Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
import Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
import Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
import Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
import Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
import Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
import Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
import Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
import Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
import Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
import Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
import Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
import Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
import Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
import Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
import Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
import Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3
import Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
import Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayProjectiveEdgeNatIso_baseChange {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M X' Y' S' P' Q' M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S']
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hj : IsPullback vX j' j vP) (hk : IsPullback vY k' k vQ) (hi : IsPullback vX i' i vM)
    (wP : vP ≫ p = p' ≫ vS) (wQ : vQ ≫ q = q' ≫ vS) (wR : vM ≫ r = r' ≫ vY)
    (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (hℓ' : IsUnit (ℓ : Γ(S', ⊤)))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))
    [hB : ∀ x, ((lerayShriekAb i r).obj (E.obj x)).IsLE (e : ℤ)]
    [hB' : ∀ x, ((lerayShriekAb i' r').obj ((E ⋙ pullPlus (smallEtalePullback vX)).obj x)).IsLE (e : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i r).obj (E.obj x))) = 0)
    (ht' : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i' r').obj ((E ⋙ pullPlus (smallEtalePullback vX)).obj x))) = 0)
    (ed : E ⋙ lerayShriekAb j p ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ)) ≅
      E ⋙ lerayShriekAb i r ⋙ DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (e : ℤ) ⋙
        shriek k ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
    (hed : ed = lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hℓ E hE ht)
    (ed' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb j' p' ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') ((e : ℤ) + 2 * (d : ℤ)) ≅
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r' ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y') (e : ℤ) ⋙
        shriek k' ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q' ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') (2 * (d : ℤ)))
    (hed' : ed' = lerayProjectiveEdgeNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' hℓ'
      (E ⋙ pullPlus (smallEtalePullback vX)) hE' ht') (x : D) :
    (smallEtalePullback vS).map (ed.hom.app x) ≫
        (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * (d : ℤ))).inv.app
          ((derivedPush q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek k).obj
            ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj ((lerayShriekAb i r).obj (E.obj x)))))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
          ((derivedBaseChange wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek k).obj
              ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj ((lerayShriekAb i r).obj (E.obj x))))) ≫
            (derivedPush q').map ((exactPlusSingleNatIso (smallEtalePullback vQ) 0).hom.app
                ((shriek k).obj ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj
                  ((lerayShriekAb i r).obj (E.obj x)))) ≫
              (DerivedCategory.Plus.singleFunctor _ 0).map
                ((shriekCartesianIso k vQ vY k' hk).hom.app
                    ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj
                      ((lerayShriekAb i r).obj (E.obj x))) ≫
                  (shriek k').map ((exactPlusHomologyNatIso (smallEtalePullback vY) (e : ℤ)).inv.app
                      ((lerayShriekAb i r).obj (E.obj x)) ≫
                    (DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).map
                      ((lerayShriekBaseChange hi wR).app (E.obj x)))))) =
      (exactPlusHomologyNatIso (smallEtalePullback vS) ((e : ℤ) + 2 * (d : ℤ))).inv.app
          ((lerayShriekAb j p).obj (E.obj x)) ≫
        (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map
          ((lerayShriekBaseChange hj wP).app (E.obj x)) ≫
        ed'.hom.app x := by sorry
