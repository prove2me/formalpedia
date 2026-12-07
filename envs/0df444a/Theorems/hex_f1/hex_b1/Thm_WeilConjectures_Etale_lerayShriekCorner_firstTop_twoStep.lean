-- Prove2me | Theorems.hex_f1.hex_b1.Thm_WeilConjectures_Etale_lerayShriekCorner_firstTop_twoStep
-- name    : WeilConjectures.Etale.lerayShriekCorner_firstTop_twoStep
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T22:52:58.776585+00:00
-- url     : https://prove2.me/theorems/f1b1c681-6bf8-553f-918a-02f147499554
-- title:
--   Two-step reading of the Leray corner for a first step of top degree
-- statement:
--   In the setting of `lerayShriekCorner_assoc_firstTop` (a chain $X\to T\to E\to S$ with locally projective models and fibre dimensions $e$, $0$, $d$), on $L=R(i_1,r_1)_!(G[0])$ (bounded by $2e$), the top-degree reading for $(k_1,q_1)$ followed by the exchange, the edge map on $K=H^{2e}(L)[0]$ and the reading of $(i_2,r_2)$ on $K$ equals the edge map on $L$ followed by the reading of $(i_2,r_2)$ on $L$.
--   `lerayShriekTopReadNatIso j p hp d` is the top-degree edge isomorphism $H^{e+2d}(R(j,p)_!F)\cong R^{2d}p_*\,j_!\,H^e(F)$ for complexes $F$ concentrated in degrees $\le e$ with $\ell$-primary torsion cohomology, when the fibres of $pj$ have dimension $\le d$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8.3, p. 217; Exp. XVIII, 2.7, p. 357. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_43.hex_cd.Def_WeilConjectures_Etale_LerayShriekCornerAppDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso lerayShriekTopReadNatIso exactPlusSingleNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.s1ShriekLimits
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayShriekCorner_firstTop_twoStep {K : Type} [Field K] [PerfectField K]
    {X T E S Q₁ Q M₁ M₂ : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (k₁ : T ⟶ Q₁) [IsOpenImmersion k₁] (q₁ : Q₁ ⟶ S) [IsProper q₁]
    (k : E ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E) [IsProper r₂]
    (i₁ : X ⟶ M₁) [IsOpenImmersion i₁] (r₁ : M₁ ⟶ T)
    [LocallyOfFiniteType (q₁ ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace T] [IsLocallyNoetherian S] [IsLocallyNoetherian E]
    (hq₁ : LocallyProjective K q₁) (hq : LocallyProjective K q) (hr₂ : LocallyProjective K r₂)
    (h₂ : k₁ ≫ q₁ = ((i₂ ≫ r₂) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd₁ : ∀ s : S, topologicalKrullDim ↥((k₁ ≫ q₁).base ⁻¹' {s}) ≤ d)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he₂ : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ 0)
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hE : IsUnit (ℓ : Γ(E, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hL : LerayLevelDiagram ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁))
    (hGa : ∀ a : ℤ, LerayLevelDiagram ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) a))
    (base : ∀ x, ((lerayShriekAb i₂ r₂).obj ((Sp _ 0).obj ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))).IsLE 0)
    [∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ pullPlus (shriek k₁)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)).IsLE ((2 * e + 2 * 0 : ℕ) : ℤ)]
    [∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((2 * e : ℕ) : ℤ)]
    (ht₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x))) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))) = 0)
    (t₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)) = 0)
    (t₆ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayShriekTopReadNatIso k₁ q₁ hq₁ d ℓ hd₁ hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) (2 * e) ht₁).hom.app x ≫
      (derivedPush q₁ ⋙ Hp _ (2 * (d : ℤ))).map ((exactPlusSingleNatIso (shriek k₁) 0).inv.app
        ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((derivedPush q₁).obj
          ((pullPlus (shriek k₁)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp _ 0).obj x)))))))
        (by push_cast; ring : 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb k₁ q₁).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
        (by push_cast; ring : ((2 * d : ℕ) : ℤ) = ((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * 0) ℓ hd hS ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) (hGa _) t₆).hom.app x ≫
      (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
            (by simp : ((2 * 0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))) ≫
          (lerayShriekTopReadNatIso i₂ r₂ hr₂ 0 ℓ he₂ hE ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) 0 t₅).hom.app x ≫
          (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r₂).map ((Sp _ 0).map ((shriek i₂).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).hom.app ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)))))) =
    eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((lerayShriekAb k₁ q₁).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)))
        (by push_cast; ring : ((2 * e : ℕ) : ℤ) + 2 * (d : ℤ) = ((2 * e + 2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w k₁ q₁ k q i₂ r₂ hq₁ hq hr₂ h₂ d (2 * e + 2 * 0) ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) hL t₂).hom.app x ≫
      (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁).obj x)))
            (by push_cast; ring : ((2 * e + 2 * 0 : ℕ) : ℤ) = ((2 * e : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))) ≫
          (lerayShriekTopReadNatIso i₂ r₂ hr₂ 0 ℓ he₂ hE ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) (2 * e) ht₁).hom.app x) := by sorry
