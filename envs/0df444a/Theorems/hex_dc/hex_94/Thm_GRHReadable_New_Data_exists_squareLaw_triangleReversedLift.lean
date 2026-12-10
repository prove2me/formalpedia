-- Prove2me | Theorems.hex_dc.hex_94.Thm_GRHReadable_New_Data_exists_squareLaw_triangleReversedLift
-- name    : GRHReadable.New.Data.exists_squareLaw_triangleReversedLift
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:38.204584+00:00
-- url     : https://prove2.me/theorems/dc949963-0b1c-5563-ace0-4718aba17407
-- title:
--   GRHReadable.New.Data.exists_squareLaw_triangleReversedLift: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.New.Exchange.GRHReadable.New.LevelPlaces.GRHReadable.New.Modulus.GRHReadable.New.Rows.GRHReadable.New.SiegelWeil.GRHReadable.New.Space.GRHReadable.New.WeilData.GRHReadable.Subgroup.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.LinearMap`, `open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.SiegelWeil _root_.ComplexInnerProductSpace`):
--
--   ```lean
--   lemma exists_squareLaw_triangleReversedLift {P : Parameters} (D : Data P) {i n : ℕ}
--       (h_lt : i + (n + 1) < D.m) (hn : n + 1 ∈ D.LiftIndex)
--       {Φ₀ : D.EdgePoly false (n + 1) n} {Φ₁ : D.EdgePoly false (n + 1 + 1) (n + 1)}
--       (h_rev₀ : D.IsReversedPair false i n Φ₀) (h_rev₁ : D.IsReversedPair false i (n + 1) Φ₁)
--       {χ : ∀ ϑ : D.MFoldTwist, MulChar (triangleModulus false ϑ).ResidueRing ℂ}
--       (h_tame : ∀ ϑ : D.MFoldTwist, IsTameFor (triangleModulus false ϑ)
--         ((D.quotientPair ⟨n + 1, hn⟩).character * ϑ.toAutChar ^ (n + 1))⁻¹
--         (fun τ : NumberField.InfinitePlace D.E ↦ (D.quotientPair ⟨n + 1, hn⟩).negWeight τ) (χ ϑ)) :
--       ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ), ‖c‖ ^ 2 = C ∧
--         ∀ (y : D.TriangleForm false (i + 1) n) (L : D.TriangleForm false i (n + 1 + 1) →ₗ[ℂ] ℂ),
--           SquareLaw (χ ϑ)
--             (swapFirstTwo : D.GridIndex false 0 (n + 1) ⊕ D.GridIndex false 0 (n + 1) ≃
--               D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1)) (κ / c)
--             (fun ξ ↦ L (D.triangleReversedLift false ϑ i (n + 1) Φ₁ (Pi.single ξ.toCols₂ 1)
--               (D.triangleDatumLift false ϑ (i + 1) n (Pi.single ξ.toCols₁ 1) y)))
--             (fun η ↦ L (D.triangleDatumLift false ϑ i (n + 1) (Pi.single η.toRows₂ 1)
--               (D.triangleReversedLift false ϑ i n Φ₀ (Pi.single η.toRows₁ 1) y)))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.instStarRing𝔸f`, `GRHReadable.New.𝔸` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.AutChar`, `GRHReadable.New.CMType`, `GRHReadable.New.charsTrivialOnPrincipal` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Modulus.ResidueRing` and `GRHReadable.New.Modulus` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.Modulus.instDecidableEqResidueRing` and `GRHReadable.New.Modulus.instFintypeResidueRing` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.BlockIndex`, `GRHReadable.New.Data`, `GRHReadable.New.instFintypeBlockIndex`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.t` and `GRHReadable.New.Data.TameChar` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Exchange.IsTameFor` (definitions bundle `GRHReadableT135` of this split); `GRHReadable.New.Exchange.SquareLaw` and `GRHReadable.New.Exchange.swapFirstTwo` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.decEqBlockIndex`, `GRHReadable.New.Data.GridIndex`, `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.CriticalPair` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.EdgePoly`, `GRHReadable.New.Data.MFoldTwist`, `GRHReadable.New.Data.gridParam`, `GRHReadable.New.Data.gridSigns`, `GRHReadable.New.Data.gridSpace` and `GRHReadable.New.Data.triangleModulus` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.quotientPair` (definitions bundle `GRHReadableT166` of this split); `GRHReadable.New.Data.IsReversedPair` and `GRHReadable.New.Data.TriangleForm` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Data.triangleDatumLift` and `GRHReadable.New.Data.triangleReversedLift` (definitions bundle `GRHReadableT184` of this split).
--
--   **Used by.** The proofs of `GRHReadable_New_Data_exists_triangleLift_triangleReversedLift_comm` and `GRHReadable.New.Data.exists_triangleTransposedLift_adjoint_comm` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_68.hex_58.Def_GRHReadableT184

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instHasLogUpperCastRealCeilLogLiftsLogLogX₁ _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Selmer.instCMFieldWithRoot5040E _root_.GRHReadable.New.Selmer.localChart _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.ThetaClosure.hasProjEmbedding _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.UniversalFamily.instHasProjEmbeddingHomSchemeSchemeModuliPointIndex _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.Modulus end GRHReadable.New.Modulus
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.SiegelWeil end GRHReadable.New.SiegelWeil
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
namespace GRHReadable.Subgroup end GRHReadable.Subgroup
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

section TriangleArrows

open _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.Complex _root_.ComplexConjugate _root_.Fintype _root_.LinearMap

namespace New

open _root_.GRHReadable.New.Rows _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.WeilData _root_.GRHReadable.New.Space _root_.GRHReadable.New.Modulus _root_.GRHReadable.New.SiegelWeil _root_.ComplexInnerProductSpace

namespace Data

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

lemma exists_squareLaw_triangleReversedLift {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) (hn : n + 1 ∈ D.LiftIndex)
    {Φ₀ : D.EdgePoly false (n + 1) n} {Φ₁ : D.EdgePoly false (n + 1 + 1) (n + 1)}
    (h_rev₀ : D.IsReversedPair false i n Φ₀) (h_rev₁ : D.IsReversedPair false i (n + 1) Φ₁)
    {χ : ∀ ϑ : D.MFoldTwist, MulChar (triangleModulus false ϑ).ResidueRing ℂ}
    (h_tame : ∀ ϑ : D.MFoldTwist, IsTameFor (triangleModulus false ϑ)
      ((D.quotientPair ⟨n + 1, hn⟩).character * ϑ.toAutChar ^ (n + 1))⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ (D.quotientPair ⟨n + 1, hn⟩).negWeight τ) (χ ϑ)) :
    ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ), ‖c‖ ^ 2 = C ∧
      ∀ (y : D.TriangleForm false (i + 1) n) (L : D.TriangleForm false i (n + 1 + 1) →ₗ[ℂ] ℂ),
        SquareLaw (χ ϑ)
          (swapFirstTwo : D.GridIndex false 0 (n + 1) ⊕ D.GridIndex false 0 (n + 1) ≃
            D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1)) (κ / c)
          (fun ξ ↦ L (D.triangleReversedLift false ϑ i (n + 1) Φ₁ (Pi.single ξ.toCols₂ 1)
            (D.triangleDatumLift false ϑ (i + 1) n (Pi.single ξ.toCols₁ 1) y)))
          (fun η ↦ L (D.triangleDatumLift false ϑ i (n + 1) (Pi.single η.toRows₂ 1)
            (D.triangleReversedLift false ϑ i n Φ₀ (Pi.single η.toRows₁ 1) y))) := by
  sorry

end Data

end New

end TriangleArrows

namespace New.Data

open _root_.GRHReadable.Finset _root_.Finset _root_.Fintype _root_.GRHReadable.New.Exchange _root_.GRHReadable.Subgroup _root_.Subgroup _root_.GRHReadable.New.LevelPlaces

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

end New.Data

end
end GRHReadable
end
