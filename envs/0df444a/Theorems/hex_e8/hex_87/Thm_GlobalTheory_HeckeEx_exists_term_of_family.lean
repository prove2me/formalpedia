-- Prove2me | Theorems.hex_e8.hex_87.Thm_GlobalTheory_HeckeEx_exists_term_of_family
-- name    : GlobalTheory.HeckeEx.exists_term_of_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:40.4376+00:00
-- url     : https://prove2.me/theorems/e88707c6-9150-56bf-aa4e-c6901b537907
-- title:
--   Hecke Ex: exists term of family
-- statement:
--   The Hecke Ex construction uses the exists term of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeTransformOfPointLaws.lean#L105-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeTransformOfPointLaws.lean#L105-L135

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHkIsogEtaleUnique
import Definitions.hex_96.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeInFamilies
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSections
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRingStatement
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTraceEqFinsumGeometricPointsEtaleStatement
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionOfSmoothLocalDescentReducedStatement
import Definitions.hex_bc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteEtaleAlgebraPullbackAffineStatement
import Definitions.hex_1b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivHeckeKernelSchemePointsHeckeKernelsStatement
import Definitions.hex_d7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaLineGeneratorZariskiLocallyStatement
import Definitions.hex_34.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaleLinearHomFramedPointEigenbasesStatement
import Definitions.hex_7d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieDividedHomTangentImageBaseChangeStatement
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValueAtMultipleOfBaseChangedGeneratorStatement
import Definitions.hex_83.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelValueSumWeightTriangularFrameStatement
import Definitions.hex_29.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FramesDifferByIsometryOfTriangularPeriodsStatement
import Definitions.hex_22.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalIsometryOfTraceSimilitudeSqStatement
import Definitions.hex_68.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHeckeIsogenyFamilyPullbackCorrespondenceStatement
import Definitions.hex_e4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEtaleCoverListingHeckeKernelSchemeStatement
import Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCuspSectionsOfDominatedRationalIsometriesStatement
import Definitions.hex_e8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePointStatement
import Definitions.hex_0c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyGeneratorRatioLeTraceTermsStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamilyStatement
import Definitions.hex_ee.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeTransformOfPointLaws
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory.IndefiniteRowSideFullHecke.HeckePrimeDetection (TotalAt FunAt)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ}

theorem GlobalTheory.HeckeEx.exists_term_of_family (hA : admitted l P p) (hT : TotalAt Xo c P p i)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) {T : Type} [CommRing T] [IsReduced T]
    [Algebra c.F T] (y : FrPt Xo c T) {x' : Sp T ⟶ Xo.X} (hx' : x' ≫ Xo.s = sOf c T) {Ψ : Gx y.x ⟶ Gx x'}
    (hΨ : IsHeckeFam P p i Ψ) {m : ℕ} {σ : Fin m → (Over.mk y.x ⟶ Xo.univ.t.G)} (hσ : IsListed Ψ σ)
    {s₀ : LB.Sec (PPx x')} (hs₀ : SecGen x' s₀) :
    ∃ b : T, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (χ : T →ₐ[c.F] Ω) (y₁ : FrPt Xo c Ω)
      (x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx y₁.x ⟶ Gx x₁') (C : hkKer (Xo := Xo) P p i Ω y₁), FrMap χ y y₁ →
      IsFib χ.toRingHom Ψ Ψ₁ → C.1 = transKer Xo.univ.t.G Ψ₁ → χ b = term P p i f y₁ C := by sorry
