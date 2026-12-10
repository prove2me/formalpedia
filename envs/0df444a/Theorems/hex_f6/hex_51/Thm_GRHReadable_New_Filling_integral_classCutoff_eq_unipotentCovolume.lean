-- Prove2me | Theorems.hex_f6.hex_51.Thm_GRHReadable_New_Filling_integral_classCutoff_eq_unipotentCovolume
-- name    : GRHReadable.New.Filling.integral_classCutoff_eq_unipotentCovolume
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:32:21.042186+00:00
-- url     : https://prove2.me/theorems/f651e55f-35ac-5d5d-8498-3c92a43bbbf4
-- title:
--   GRHReadable.New.Filling.integral_classCutoff_eq_unipotentCovolume: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.MeasureTheory.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype`):
--
--   ```lean
--   lemma integral_classCutoff_eq_unipotentCovolume (c : S.Classes) (x : InfinitePlace E → 𝔰.G₁) :
--       ∫ u : InfinitePlace E → besselU (T := 𝔰.middleGram (1 : ℂ)),
--         ((S.classCutoff c fun v : InfinitePlace E ↦ u v * x v).toReal : ℂ)
--           ∂(.pi fun _ : InfinitePlace E ↦ 𝔰.besselHaar) = S.unipotentCovolume
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.instMeasurableSpaceMatrix_solutions` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape.middleGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType`, `GRHReadable.New.Shape.Form.G` and `GRHReadable.New.Shape.Form.besselU` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.HasPrimitiveRoot5040` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.Shape.G₁` and `GRHReadable.New.Shape.besselHaar` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.Filling.Classes` and `GRHReadable.New.Filling.classCutoff` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Filling.IsAdmissible` and `GRHReadable.New.Filling.unipotentCovolume` (definitions bundle `GRHReadableT080` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Filling.HasAmplitudeBlocks.adjoint_comp_rep_mul_left`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le`, `GRHReadable.New.Filling.HasAmplitudeBlocks.isNearIsometry_piTensorElem_comp` and `GRHReadable.New.Filling.HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_f6.hex_7f.Def_GRHReadableT080

section

attribute [-instance] _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.IsSchwartzBruhat.comp_add _root_.GRHReadable.New.IsSchwartzBruhat.comp_mulVec _root_.GRHReadable.New.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHReadable.New.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHReadable.New.Space.instFunLike𝒮Forall𝔸Complex _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instIsDomainPreTilt_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.not_isUnit_p _root_.GRHReadable.New.ZetaIntegral.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.fintypeStableSubspace _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instIsSchwartzBruhatCosetIndicator _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHReadable.New.isSchwartzBruhat_boxIndicator _root_.GRHReadable.New.isVacuum_vacuumFn _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section AmplitudeSums

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.Measure _root_.MeasureTheory.Measure _root_.Complex _root_.ENNReal _root_.GRHReadable.Finset _root_.Finset _root_.Fintype

namespace New.Filling

section GeneralBlocks

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {side : FullOrCut}

variable [S.IsAdmissible]

variable [HasPrimitiveRoot5040 E]

variable {T : Set (S.G E)}

lemma integral_classCutoff_eq_unipotentCovolume (c : S.Classes) (x : InfinitePlace E → 𝔰.G₁) :
    ∫ u : InfinitePlace E → besselU (T := 𝔰.middleGram (1 : ℂ)),
      ((S.classCutoff c fun v : InfinitePlace E ↦ u v * x v).toReal : ℂ)
        ∂(.pi fun _ : InfinitePlace E ↦ 𝔰.besselHaar) = S.unipotentCovolume := by
  sorry

end GeneralBlocks

end New.Filling

end AmplitudeSums
end GRHReadable
end
