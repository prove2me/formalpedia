-- Prove2me | Theorems.hex_dd.hex_6f.Thm_GRHReadable_New_Filling_IsFillingData_massIntegral_mul_le_of_relIndex_eq
-- name    : GRHReadable.New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:52:26.805554+00:00
-- url     : https://prove2.me/theorems/dd6f5517-2e85-5d4d-a293-85294bddb323
-- title:
--   GRHReadable.New.Filling.IsFillingData.massIntegral_mul_le_of_relIndex_eq: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.Floors.GRHReadable.New.Floors.IntegralPlace.GRHReadable.Subgroup.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Pi _root_.Finset.Pi _root_.MeasureTheory.Pi _root_.GRHReadable.New.Floors.IntegralPlace`):
--
--   ```lean
--   theorem IsFillingData.massIntegral_mul_le_of_relIndex_eq (h : S.IsFillingData T F)
--       (hT : T ⊆ S.chosenPlacesAndConj) (Z : F.IntermediateGroup)
--       (h_index : Z.val.relIndex (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) =
--         S.levelPrime 0 ^ 𝔰.r - 1) :
--       F.massIntegral Z *
--             F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
--           ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ≤
--         F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
--           F.groupMeasure Z
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.LocField`, `GRHReadable.New.U`, `GRHReadable.New.instMeasurableSpaceMatrix_solutions` and `GRHReadable.New.instMeasureSpaceLocField` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Shape.Form.G` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Shape.k` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.Shape.r` (definitions bundle `GRHReadableT009` of this split); `GRHReadable.New.LocProd`, `GRHReadable.New.WeilData` and `GRHReadable.New.SemilocalField` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.unitaryLevel` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.Finset.StarStable` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.instSemilocalFieldLocProd` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.instStarRingLocProd` and `GRHReadable.New.Filling.latticeMiddle` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Floors.PlaceData` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Floors.IntegralPlace` and `GRHReadable.New.Floors.IntegralPlace.integers` (definitions bundle `GRHReadableT051` of this split); `GRHReadable.New.Floors.PlaceData.groupMeasure` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Filling.IsAdmissible` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.Floors.PlaceData.congruenceSubgroup` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Filling.IsFillingData` and `GRHReadable.New.Filling.chosenPlacesAndConj` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Floors.PlaceData.IntermediateGroup` and `GRHReadable.New.Floors.PlaceData.massIntegral` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Filling.IsFillingData.exists_intermediateGroup_places` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSymm _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.instNontrivialLocProdRamifiedPlaces _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.complexPlace _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOCProdRing _root_.GRHReadable.New.Variety.PadicTest.instAlgebraOFlatTiltRing _root_.GRHReadable.New.Variety.PadicTest.instNontrivialProdRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraAinfOC _root_.GRHReadable.New.Variety.instAlgebraAinfOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeElemFinPlacePlacesDividing _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instIsStdProdHomStdSpace _root_.GRHReadable.New.instIsStdStdSpace _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Valued _root_.GRHReadable.New.Floors _root_.ENNReal _root_.GRHReadable.Subgroup _root_.Subgroup _root_.MeasureTheory.Subgroup _root_.Pi _root_.Finset.Pi _root_.MeasureTheory.Pi _root_.GRHReadable.New.Floors.IntegralPlace

section OnePlace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

variable [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
  {T T₀ : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

theorem IsFillingData.massIntegral_mul_le_of_relIndex_eq (h : S.IsFillingData T F)
    (hT : T ⊆ S.chosenPlacesAndConj) (Z : F.IntermediateGroup)
    (h_index : Z.val.relIndex (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) =
      S.levelPrime 0 ^ 𝔰.r - 1) :
    F.massIntegral Z *
          F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
        ENNReal.ofReal (S.b ^ (6 * 𝔰.k)) ≤
      F.massIntegral (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram) *
        F.groupMeasure Z := by
  sorry

end OnePlace

end New.Filling
end GRHReadable
end
