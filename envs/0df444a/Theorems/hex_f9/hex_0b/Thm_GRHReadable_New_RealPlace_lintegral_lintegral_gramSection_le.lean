-- Prove2me | Theorems.hex_f9.hex_0b.Thm_GRHReadable_New_RealPlace_lintegral_lintegral_gramSection_le
-- name    : GRHReadable.New.RealPlace.lintegral_lintegral_gramSection_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:27:56.215096+00:00
-- url     : https://prove2.me/theorems/f90b08c3-9330-5bc7-b5e6-a7b8512f35fe
-- title:
--   GRHReadable.New.RealPlace.lintegral_lintegral_gramSection_le: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Function.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.Set.GRHReadable.Subgroup.GRHReadable`, with `open GRHReadable`, `open _root_.Complex _root_.ComplexOrder _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Matrix.Norms.L2Operator _root_.Real`):
--
--   ```lean
--   lemma New.RealPlace.lintegral_lintegral_gramSection_le {𝔰 : Shape} {P c : ℝ} (hP : 1 ≤ P)
--       (hc : 0 < c) {Q : Set 𝔰.FrameMatrix} (hQ : MeasurableSet Q)
--       (h_disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z) (h_cell : ∀ Z ∈ Q, IsBoundedInCell Z P)
--       {w : 𝔰.G₁ → ENNReal} (hw : Measurable w) (hw_inv : besselS.FixesLeft w) :
--       ∫⁻ Z : 𝔰.FrameMatrix in Q,
--           ∫⁻ ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0,
--             w (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹) ∂𝔰.fixerMeasure c ≤
--         ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.U` and `GRHReadable.New.instMeasurableSpaceMatrix_solutions` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.instMeasureSpaceMatrixOfFintype_solutions`, `GRHReadable.Subgroup.FixesLeft`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape.middleGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.Shape.Form.G` and `GRHReadable.New.Shape.Form.besselU0` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Shape.n` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Shape.Form.besselS` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.New.besselQuotMeasure`, `GRHReadable.New.RealPlace.embedH`, `GRHReadable.New.Shape.FrameMatrix` and `GRHReadable.New.Shape.G₁` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.RealPlace.gramDiscReal` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.RealPlace.IsBoundedInCell`, `GRHReadable.New.RealPlace.gramSection` and `GRHReadable.New.Shape.fixerMeasure` (definitions bundle `GRHReadableT075` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.BesselSystem.isL2Contraction_gramSection` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_c9.hex_ca.Def_GRHReadableT075

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHReadable.New.instContinuousAddComplex_solutions _root_.GRHReadable.New.instFactIsOpenCoeSubgroup_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHReadable.New.instIsHaarMeasureGVolume _root_.GRHReadable.New.instIsHaarMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsPrecompleteOfFinite_solutions _root_.GRHReadable.New.instIsProbabilityMeasureSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactUHaarK _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMeasurableInvG _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSFiniteGVolume _root_.GRHReadable.New.instSMulCommClassComplexReal_solutions _root_.GRHReadable.New.instSMulDistribClass_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.New.isOpen_ker_cyclotomicCharMod _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.New.wittAction _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.Set end GRHReadable.Set
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section SobolevCell

open _root_.Complex _root_.ComplexOrder _root_.GRHReadable.Set _root_.Set _root_.Metric _root_.GRHReadable.Function _root_.Function _root_.Fintype _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Matrix.Norms.L2Operator _root_.Real

lemma New.RealPlace.lintegral_lintegral_gramSection_le {𝔰 : Shape} {P c : ℝ} (hP : 1 ≤ P)
    (hc : 0 < c) {Q : Set 𝔰.FrameMatrix} (hQ : MeasurableSet Q)
    (h_disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z) (h_cell : ∀ Z ∈ Q, IsBoundedInCell Z P)
    {w : 𝔰.G₁ → ENNReal} (hw : Measurable w) (hw_inv : besselS.FixesLeft w) :
    ∫⁻ Z : 𝔰.FrameMatrix in Q,
        ∫⁻ ω : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) × (𝔰.middleGram (1 : ℂ)).besselU0,
          w (gramSection Z * ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹) ∂𝔰.fixerMeasure c ≤
      ENNReal.ofReal ((2 * P ^ 2) ^ (2 * 𝔰.n ^ 2)) * ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  sorry

end SobolevCell
end GRHReadable
end
