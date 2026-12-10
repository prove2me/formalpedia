-- Prove2me | Theorems.hex_e6.hex_6f.Thm_GRHReadable_New_Data_exists_sum_choiceFn_eq_integral
-- name    : GRHReadable.New.Data.exists_sum_choiceFn_eq_integral
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:10:00.379926+00:00
-- url     : https://prove2.me/theorems/e66fad5b-73aa-5f8d-948b-773ce7ef799c
-- title:
--   GRHReadable.New.Data.exists_sum_choiceFn_eq_integral: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.Fock.GRHReadable.New.Rows.GRHReadable.New.WeilData.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Prod _root_.Sum`):
--
--   ```lean
--   lemma exists_sum_choiceFn_eq_integral {o : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
--       (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
--       (h_int : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)))
--       (g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ))
--       (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing → ℂ) :
--       ∃ c : ChoiceIndex j → ℂ, ∀ g : New.G D.E (D.signsW j),
--         ∑ i : ChoiceIndex j, c i * choiceFn j i g =
--         ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), carrierForm D.E D.m (g₁ * (h, 1)) *
--           modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
--             (D.untwistedModulus 2) Ψ (paddedMinorProd j) (g₁ * (h, 1)) (G.sum (g, 1)) *
--           holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.G`, `GRHReadable.New.GInf`, `GRHReadable.New.Gf`, `GRHReadable.New.USign`, `GRHReadable.New.instStarRing𝔸f`, `GRHReadable.New.signMatrix`, `GRHReadable.New.𝔸` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.instDecidableEqInfinitePlace_solutions` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.AutChar`, `GRHReadable.New.CMType`, `GRHReadable.New.charsTrivialOnPrincipal` and `GRHReadable.New.stdSpace` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.measureSpaceU` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.instIsHermitianInvolutionSignMatrix` and `GRHReadable.New.G.sum` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.signedSpace` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Parameters.instCMTypeE` and `GRHReadable.New.Parameters.instHasPrimitiveRoot5040E` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.instIsLevelPrincipalLevelOfFactNeRingOfIntegersOfNat` and `GRHReadable.New.principalLevel` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.holMinorsPi` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.IsPosFirstOrder` (definitions bundle `GRHReadableT052` of this split); `GRHReadable.New.Space.hasFiniteType_of_isLevel` (definitions bundle `GRHReadableT063` of this split); `GRHReadable.New.Modulus.ResidueRing` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.WeilData.upsilonU1` (definitions bundle `GRHReadableT091` of this split); `GRHReadable.New.Modulus.instFintypeResidueRing` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.modKernel` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.StdClasses` (definitions bundle `GRHReadableT108` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.piM` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.instFintypeStdClasses` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Rows.rapidOfLevel` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Data.CarrierIndex`, `GRHReadable.New.Data.ChoiceIndex`, `GRHReadable.New.Data.FirstFactorIndex`, `GRHReadable.New.Data.FlatIndex`, `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.PadIndex`, `GRHReadable.New.Data.RowChoice`, `GRHReadable.New.Data.reducedHalfGap`, `GRHReadable.New.Data.signsW` and `GRHReadable.New.Data.untwistedModulus` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.fact_piM_pow_ne_zero` (definitions bundle `GRHReadableT159` of this split); `GRHReadable.New.Data.padSigns` (definitions bundle `GRHReadableT163` of this split); `GRHReadable.New.Data.carrierChar`, `GRHReadable.New.Data.choiceFn`, `GRHReadable.New.Data.paddedMinorProd` and `GRHReadable.New.Rows.carrierForm` (definitions bundle `GRHReadableT172` of this split); `GRHReadable.New.Data.flatKernelWeight` and `GRHReadable.New.Data.paddedSpace` (definitions bundle `GRHReadableT175` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_choiceFn_approx` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_30.hex_87.Def_GRHReadableT172
import Definitions.hex_b8.hex_29.Def_GRHReadableT175

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Filling.sigmaFinite_orbitMeasure _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsHaarMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatGroupMeasureκNeK₀ComplexData _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁FixerHaar _root_.GRHReadable.New.RealPlace.instSFiniteSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁GramSectionMeasure _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Shape.besselGraphMeasure_finiteOnCompacts _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulLeftInvariant _root_.GRHReadable.New.Shape.besselGraphMeasure_isMulRightInvariant _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsClosedProdSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixCoeBesselGraph _root_.GRHReadable.New.instIsHaarMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsOpenPosMeasureSubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraphBesselGraphMeasure _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSecondCountableTopologySubtypeProdGeneralLinearGroupBesselIndexComplexMemSubgroupG₁κUOfNatMatrixBesselGraph _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instSFiniteProdSubtypeGeneralLinearGroupκComplexMemSubgroupUOfNatMatrixBesselIndexGMiddleGramBesselU0FixerMeasure _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.Fock end GRHReadable.New.Fock
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

section NaturalFormNear

open _root_.NumberField _root_.GRHReadable.Matrix _root_.Matrix _root_.MvPolynomial _root_.GRHReadable.Finset _root_.Finset _root_.Matrix.Norms.L2Operator _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Fock _root_.GRHReadable.New.WeilData _root_.Fintype _root_.Prod _root_.Sum

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

lemma exists_sum_choiceFn_eq_integral {o : D.CarrierIndex → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (h_int : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D)))
    (g₁ : New.G D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ))
    (Ψ : Matrix (D.RowIndex ⊕ PadIndex j) D.CarrierIndex (D.untwistedModulus 2).ResidueRing → ℂ) :
    ∃ c : ChoiceIndex j → ℂ, ∀ g : New.G D.E (D.signsW j),
      ∑ i : ChoiceIndex j, c i * choiceFn j i g =
      ∫ h : GInf D.E (1 ⊕ᵥ -1 : D.CarrierIndex → ℤˣ), carrierForm D.E D.m (g₁ * (h, 1)) *
        modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (paddedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
          (D.untwistedModulus 2) Ψ (paddedMinorProd j) (g₁ * (h, 1)) (G.sum (g, 1)) *
        holMinorsPi (1 ⊕ᵥ -1) (flatKernelWeight D) h := by
  sorry

end NaturalFormNear

end New.Data
end GRHReadable
end
