-- Prove2me | Theorems.hex_e5.hex_08.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_comp_baseChange_point
-- name    : WeilConjectures.Etale.lerayNative_qfTraceConst_comp_baseChange_point
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T04:21:43.151951+00:00
-- url     : https://prove2.me/theorems/e50855ed-dac8-5480-bfc5-661820f620a7
-- title:
--   (Var 3) in degree zero pulled back along a point of the base
-- statement:
--   Let $K$ be algebraically closed, $T$ locally Noetherian, separated and locally of finite type over $K$, and $X'\xrightarrow{b}X\xrightarrow{u}T$, $bu:X'\to T$ quasi-finite, flat, of finite presentation with finite locally projective models $m,a,a'$ satisfying the hypotheses of `lerayNative_qfTraceConst_comp` ($\sigma$ = `qfTraceConst`). Let $x:\operatorname{Spec}K\to T$ be a point and $m_s,a_s,a'_s$ models over $\operatorname{Spec}K$ of maps $X'_s\to X_s\to\operatorname{Spec}K$ satisfying the same hypotheses, related to $m,a,a'$ by six cartesian squares: the open immersions and the finite projections of $m_s,a_s,a'_s$ are the base changes of those of $m,a,a'$ along $X'_s\to X'$, $X_s\to X$ and $x$. If the degree-zero form of (Var 3) holds for $m_s,a_s,a'_s$ at level $\nu$ (the Leray composition isomorphism of degrees $(0,0)$ followed by $R^0(a_s)_!(\sigma_{m_s})$ and $\sigma_{a_s}$ equals $\sigma_{a'_s}$), then the pullback along $x$ of the corresponding composite for $m,a,a'$ at level $\nu$ equals the pullback along $x$ of $\sigma_{a'}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, end of the proof, p. 264 (reduction by base change to an algebraically closed field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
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
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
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

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayNative_qfTraceConst_comp_baseChange_point {K : Type} [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime]
    {T : Scheme.{0}} (w : T ⟶ Spec (.of K)) [LocallyOfFiniteType w] [IsSeparated w] [IsLocallyNoetherian T]
    {X' X : Scheme.{0}}
    {b : X' ⟶ X} [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p]
    {bu : X' ⟶ T} [Flat bu] [LocallyOfFinitePresentation bu] [LocallyQuasiFinite bu]
    (a' : Model bu) [IsFinite a'.p]
    [LocallyOfFiniteType (a'.p ≫ w)] [LocallyOfFiniteType (a.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X'] [IsLocallyNoetherian X]
    (hp : LocallyProjective K a'.p) (hq : LocallyProjective K a.p) (hr : LocallyProjective K m.p)
    (h : a'.j ≫ a'.p = ((m.j ≫ m.p) ≫ a.j) ≫ a.p)
    (hd : ∀ s : T, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : X, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(X, ⊤))) (hS : IsUnit (ℓ : Γ(T, ⊤))) (ν : ℕ) (x : Spec (.of K) ⟶ T)
    {X's Xs : Scheme.{0}}
    {bs : X's ⟶ Xs} [Flat bs] [LocallyOfFinitePresentation bs] [LocallyQuasiFinite bs]
    (ms : Model bs) [IsFinite ms.p]
    {us : Xs ⟶ Spec (.of K)} [Flat us] [LocallyOfFinitePresentation us] [LocallyQuasiFinite us]
    (as : Model us) [IsFinite as.p]
    {bus : X's ⟶ Spec (.of K)} [Flat bus] [LocallyOfFinitePresentation bus] [LocallyQuasiFinite bus]
    (a's : Model bus) [IsFinite a's.p]
    [LocallyOfFiniteType (a's.p ≫ 𝟙 (Spec (.of K)))] [LocallyOfFiniteType (as.p ≫ 𝟙 (Spec (.of K)))]
    [TopologicalSpace.NoetherianSpace X's] [IsLocallyNoetherian Xs]
    (hps : LocallyProjective K a's.p) (hqs : LocallyProjective K as.p) (hrs : LocallyProjective K ms.p)
    (hfib : a's.j ≫ a's.p = ((ms.j ≫ ms.p) ≫ as.j) ≫ as.p)
    (hds : ∀ s : Spec (.of K), topologicalKrullDim ↥((as.j ≫ as.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hes : ∀ y : Xs, topologicalKrullDim ↥((ms.j ≫ ms.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hYs : IsUnit (ℓ : Γ(Xs, ⊤))) (hSs : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    {vX' : X's ⟶ X'} {vX : Xs ⟶ X} {vM : ms.P ⟶ m.P} {vQ : as.P ⟶ a.P} {vP : a's.P ⟶ a'.P}
    (hI : IsPullback vX' ms.j m.j vM) (hR : IsPullback vM ms.p m.p vX)
    (hK' : IsPullback vX as.j a.j vQ) (hQ : IsPullback vQ as.p a.p x)
    (hJ : IsPullback vX' a's.j a'.j vP) (hP : IsPullback vP a's.p a'.p x)
    (hKx : (lerayNativeLevelsNatIso (𝟙 (Spec (.of K))) a's.j a's.p as.j as.p ms.j ms.p hps hqs hrs hfib 0 0 ℓ hds hes
        hYs hSs).hom.app ν ≫
      (RfShriek.higher as.j as.p (2 * 0)).map (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst ms) :
          CurveTr.Dsh ℓ X's ⋙ higher ms 0 ⟶ CurveTr.Dsh ℓ Xs).app ν) ≫
      (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst as) :
          CurveTr.Dsh ℓ Xs ⋙ higher as 0 ⟶ CurveTr.Dsh ℓ (Spec (.of K))).app ν) =
      (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a's) :
          CurveTr.Dsh ℓ X's ⋙ higher a's 0 ⟶ CurveTr.Dsh ℓ (Spec (.of K))).app ν)) :
    (smallEtalePullback x).map
      ((lerayNativeLevelsNatIso w a'.j a'.p a.j a.p m.j m.p hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m) :
          CurveTr.Dsh ℓ X' ⋙ higher m 0 ⟶ CurveTr.Dsh ℓ X).app ν) ≫
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ T).app ν)) =
    (smallEtalePullback x).map (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a') :
          CurveTr.Dsh ℓ X' ⋙ higher a' 0 ⟶ CurveTr.Dsh ℓ T).app ν) := by sorry
