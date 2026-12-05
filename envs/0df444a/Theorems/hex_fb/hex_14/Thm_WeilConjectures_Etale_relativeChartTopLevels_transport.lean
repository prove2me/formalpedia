-- Prove2me | Theorems.hex_fb.hex_14.Thm_WeilConjectures_Etale_relativeChartTopLevels_transport
-- name    : WeilConjectures.Etale.relativeChartTopLevels_transport
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T00:50:13.299368+00:00
-- url     : https://prove2.me/theorems/fb1467a6-bb09-5b81-8920-60466f2f7865
-- title:
--   Transport of the relative chart trace along an isomorphism of the target
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $A$ finitely generated over $K$, $u:X\to\mathbb A^d_A$ a flat quasi-finite chart of finite presentation with finite locally projective model $a$, $C$ a model of $\mathbb A^d_A$, $c$ a model of $X\to\operatorname{Spec}A$, $e:Y''\cong\mathbb A^d_A$, $u'=e^{-1}u$, $a'=(a.j,e^{-1}a.p)$ and $C_e=(C.j\,e,C.p)$, with fibre dimensions $\le d$ and $0$ and $\ell$ invertible on $Y''$ and $\operatorname{Spec}A$. Then the relative chart trace $t(u;a,C,c)$ equals the Leray composition isomorphism for $(c;a';C_e)$ (degrees $(d,0)$), followed by $R^{2d}(C_e)_!$ of the degree-zero trace $\sigma_{a'}$ (`qfTraceConst`), then the transport of the source along $e$ and the top trace of $C$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.7 (2.7.2), 2.8 (2.8.1, 2.8.2) and 2.9 b), pp. 357–359; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2–5.2.4, pp. 221–223, and 6.2.3 (Var 2), pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_8e.hex_f8.Def_WeilConjectures_Etale_RelativeChartTopLevelsHeavy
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
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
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
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.relativeChartTopLevels_transport (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ (Spec (.of (MvPolynomial (Fin d) A))))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (hc : LocallyProjective K c.p)
    {Y'' : Scheme.{0}} (e : Y'' ≅ (Spec (.of (MvPolynomial (Fin d) A)))) [IsLocallyNoetherian Y''] [IsLocallyNoetherian (Spec (.of A))]
    [Flat (u ≫ e.inv)] [LocallyOfFinitePresentation (u ≫ e.inv)] [IsFinite (a.p ≫ e.inv)]
    (ha' : LocallyProjective K (a.p ≫ e.inv))
    [LocallyOfFiniteType (c.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))] [LocallyOfFiniteType (C.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))]
    (hfac : c.j ≫ c.p = ((a.j ≫ (a.p ≫ e.inv)) ≫ (e.hom ≫ C.j)) ≫ C.p)
    (hdim : ∀ s : Spec (.of A), topologicalKrullDim ↥(((e.hom ≫ C.j) ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hdim₀ : ∀ y : Y'', topologicalKrullDim ↥((a.j ≫ (a.p ≫ e.inv)).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Y'', ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) :
    relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p (e.hom ≫ C.j) C.p a.j (a.p ≫ e.inv) hc hC ha' hfac d 0 ℓ
          hdim hdim₀ hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j (a.p ≫ e.inv) 0 ⋙
              RfShriek.higher (e.hom ≫ C.j) C.p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (f := u ≫ e.inv) ⟨a.P, a.j, a.p ≫ e.inv, by rw [← Category.assoc, a.fac]⟩))
          (RfShriek.higher (e.hom ≫ C.j) C.p (2 * d)) ≫
        (higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC).hom) := by sorry
