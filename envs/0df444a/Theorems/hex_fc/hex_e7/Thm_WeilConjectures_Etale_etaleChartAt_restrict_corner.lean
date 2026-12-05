-- Prove2me | Theorems.hex_fc.hex_e7.Thm_WeilConjectures_Etale_etaleChartAt_restrict_corner
-- name    : WeilConjectures.Etale.etaleChartAt_restrict_corner
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T13:12:37.072749+00:00
-- url     : https://prove2.me/theorems/fce7533c-b51d-5ab6-826d-07a6534ffe2f
-- title:
--   Restriction of the étale side of (2.9.3) to one copy
-- statement:
--   Let $K$ be algebraically closed, $\ell$ invertible, $A$, $A'$ finitely generated $K$-algebras, $e\in\mathbb N$, $\chi:A'\to K$ with $\sigma=\operatorname{Spec}\chi$ an open immersion and $\sigma'=\operatorname{Spec}\chi[x]$, and the data of $\texttt{etaleChartAt}(u;m,C',c)$. At each level $\nu$, the Leray corner $E$ for $(c_\sigma;(\sigma',1);c)$, followed by $R^{2e}(c)_!$ of the open counit $\kappa_{\sigma'}$ and by $\texttt{etaleChartAt}(u;m,C',c)$, equals $\texttt{etaleChartAt}(\sigma u;m_\sigma,C'_\sigma,c_\sigma)$, where $m_\sigma$, $c_\sigma$ restrict the open parts along $\sigma$, $\sigma'$ and $C'_\sigma$ is pulled back from $C'$.
--   `etaleChartAt` is the other side of SGA 4 XVIII (2.9.3): for an étale $u:\operatorname{Spec}A'\to\operatorname{Spec}A$, the composite $\operatorname{Tr}_u\circ u_!(\operatorname{Tr}_{b'})$ of the top trace of $b':\mathbb A^e_{A'}\to\operatorname{Spec}A'$ and the degree-zero trace of $u$, read on a model $c$ of $\mathbb A^e_{A'}\to\operatorname{Spec}A$; `etaleChartTopLevels` is the same composite before the model $c$ is fixed.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 e), (2.9.2)–(2.9.3) and proof, p. 361. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_bb.hex_b4.Def_WeilConjectures_Etale_EtaleChartAtHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_47.hex_a4.Def_WeilConjectures_Etale_LerayShriekLevelsHeavy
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
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.etaleChartAt_restrict_corner (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {A' : Type} [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ) (χ : A' →ₐ[K] K)
    (σ : Spec (.of K) ⟶ Spec (.of A')) [IsOpenImmersion σ]
    (hσ : Spec.map (CommRingCat.ofHom χ.toRingHom) = σ)
    (σ' : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of (MvPolynomial (Fin e) A'))) [IsOpenImmersion σ']
    (hσ' : Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin e) χ.toRingHom)) = σ')
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) K)))]
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf' : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    (uσ : Spec (.of K) ⟶ Spec (.of A)) [Flat uσ] [LocallyOfFinitePresentation uσ] [LocallyQuasiFinite uσ]
    (huσ : σ ≫ u = uσ)
    (mσ : Model uσ)
    (hmσ : mσ = ({ P := m.P, j := σ ≫ m.j, p := m.p, fac := by rw [Category.assoc, m.fac, huσ] } : Model uσ))
    [IsFinite mσ.p] (hmσ' : LocallyProjective K mσ.p)
    (C'σ : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K)))))
    (hC'σ : LocallyProjective K C'σ.p) {vσ : C'σ.P ⟶ C'.P}
    (hJσ : IsPullback σ' C'σ.j C'.j vσ) (hPσ : IsPullback vσ C'σ.p C'.p σ)
    {fσ : Spec (.of (MvPolynomial (Fin e) K)) ⟶ Spec (.of A)} (hfσ : σ' ≫ f = fσ)
    (hfσ' : Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin e) K))) ≫ uσ = fσ)
    (cσ : Model fσ)
    (hcσ : cσ = ({ P := c.P, j := σ' ≫ c.j, p := c.p, fac := by rw [Category.assoc, c.fac, hfσ] } : Model fσ))
    (hcσ' : LocallyProjective K cσ.p)
    [IsLocallyNoetherian (Spec (.of A))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hι : LocallyProjective K (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))))
    (hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (e + 0 : ℕ))
    (h₁ : cσ.j ≫ cσ.p = ((σ' ≫ 𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) ≫ c.j) ≫ c.p)
    [∀ x, ((lerayShriekAb σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A'))))).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙ higher cσ (2 * e) ≅
      CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))) ⋙
        RfShriek.higher σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) 0 ⋙ RfShriek.higher c.j c.p (2 * e))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      cσ.j cσ.p c.j c.p σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) hcσ' hc hι h₁ (e + 0) 0 ℓ hdc hS
      (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) K))))
      (constantLevelComplex_isLevel ℓ (Spec (.of (MvPolynomial (Fin e) K))))
      (fun x b => constantLevelShriek_isPrimary ℓ σ' (𝟙 (Spec (.of (MvPolynomial (Fin e) A')))) x b))) :
    E.hom.app ν ≫ (RfShriek.higher c.j c.p (2 * e)).map ((openCounitLevels ℓ σ').app ν) ≫
        (etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf' c hc).app ν =
      (etaleChartAt ℓ hℓ A K e uσ mσ hmσ' C'σ hC'σ hfσ' cσ hcσ').app ν := by sorry
