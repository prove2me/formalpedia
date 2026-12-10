-- Prove2me | Theorems.hex_e0.hex_7d.Thm_GRHReadable_New_Filling_IsFillingData_mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing
-- name    : GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:52:27.230983+00:00
-- url     : https://prove2.me/theorems/e07d830e-92b2-5e53-9705-955c75959a83
-- title:
--   GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.MeasureTheory.GRHReadable.NNReal.GRHReadable.New.CoordChange.GRHReadable.New.Floors.GRHReadable.New.Floors.FloorGroups.GRHReadable.New.Floors.IntegralPlace.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData.GRHReadable.Set.GRHReadable.New.Filling`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder`):
--
--   ```lean
--   lemma IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing [WeilData E]
--       (hF : S.IsFillingData T F) {side : FullOrCut}
--       {Z : F.IntermediateGroup} {ι J : Type} [Fintype ι] [Fintype J] {c c' : ι → S.Classes}
--       {γ : ι → S.G E} {n : ι → S.latticeStabilizer}
--       (h_inj : (fun i : ι ↦ (c' i, S.reduction (n i), γ i)).Injective)
--       (h_leftClass : ∀ i k : ι, c i = c k)
--       (hγ : ∀ i : ι, γ i ∈ floorGroup 𝔰.ϱ)
--       (h_tail : ∀ i k : ι, S.frameProducts (γ i) 𝔰.top 𝔰.top = S.frameProducts (γ k) 𝔰.top 𝔰.top)
--       (h_col : ∀ (i k : ι) (l : 𝔰.κ),
--         (γ i).val.val (𝔰.indexX₀ l) 𝔰.z = (γ k).val.val (𝔰.indexX₀ l) 𝔰.z)
--       (hn : ∀ i : ι, S.toPlaces T (n i) ∈ Z.val)
--       (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (γ i)))
--       {e : 𝔰.BesselIndex → LocProd T}
--       (he : ∀ i : ι, orbitPoint 𝔰.top (S.toPlaces T (S.translateByClassReps (c i) (c' i) (γ i)))⁻¹ =
--         e)
--       {a : J → ℕ → Eˣ} {R : Matrix J J ℂ} (R_psd : R.PosSemidef) {ρ : J → ℝ} {w : ℝ}
--       (hR : ∀ i : ι, R = .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
--         (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
--         (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ i)))
--       (h_weight : ∀ p : J, ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal = w)
--       (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
--         (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T) :
--       let ω (p : J) : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ a p
--       F.measureH F.congruenceSubgroup * (F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets) *
--           ∑ i : ι, .ofReal (w ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
--             (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2) ≤
--         .ofReal (∑ p : J, ∑ q : J, R p q * F.fiberPairing Z (ω p) (ω q) e).re
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.LocField`, `GRHReadable.New.ResField`, `GRHReadable.New.U`, `GRHReadable.New.instMeasurableSpaceMatrix_solutions`, `GRHReadable.New.instMeasureSpaceLocField`, `GRHReadable.New.instStarRing𝔸f`, `GRHReadable.New.isIntegral_rat` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape`, `GRHReadable.New.instDecidableEqInfinitePlace_solutions`, `GRHReadable.New.Shape.BesselIndex`, `GRHReadable.New.Shape.MiddleIndex`, `GRHReadable.New.Shape.middleGram`, `GRHReadable.New.Shape.top`, `GRHReadable.New.Shape.z` and `GRHReadable.New.Shape.Form.splitGram` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.Core.numInfPlaces` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.CMType` and `GRHReadable.New.Shape.Form.G` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.measureSpaceU` and `GRHReadable.New.Shape.k` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.Shape.indexX₀` (definitions bundle `GRHReadableT009` of this split); `GRHReadable.New.LocProd`, `GRHReadable.New.WeilData` and `GRHReadable.New.SemilocalField` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Floors.FloorGroups.orbitPoint`, `GRHReadable.New.Floors.FloorGroups.weylElem` and `GRHReadable.New.Shape.Form.floorGroup` (definitions bundle `GRHReadableT024` of this split); `GRHReadable.New.unitaryLevel` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.Finset.StarStable` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.FullOrCut`, `GRHReadable.New.besselOrbitalIntegral`, `GRHReadable.New.instSemilocalFieldLocProd`, `GRHReadable.New.BesselSystem`, `GRHReadable.New.RealPlace.isHermitianInvolution_J₁` and `GRHReadable.New.Shape.G₁` (definitions bundle `GRHReadableT034` of this split); `GRHReadable.New.instIsHermitianUnitBesselIndexSplitGramOfMiddleIndex` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Filling`, `GRHReadable.New.instStarRingLocProd`, `GRHReadable.New.Filling.Classes`, `GRHReadable.New.Filling.G`, `GRHReadable.New.Filling.GFin`, `GRHReadable.New.Filling.ResidueGL`, `GRHReadable.New.Filling.frameProducts`, `GRHReadable.New.Filling.ideleM`, `GRHReadable.New.Filling.latticeMiddle`, `GRHReadable.New.Filling.latticeStabilizer`, `GRHReadable.New.Filling.ratMiddle`, `GRHReadable.New.Filling.ratToInf`, `GRHReadable.New.Filling.reduction` and `GRHReadable.New.Filling.translateByClassReps` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Floors.PlaceData` (definitions bundle `GRHReadableT050` of this split); `GRHReadable.New.Floors.IntegralPlace` and `GRHReadable.New.Floors.IntegralPlace.integers` (definitions bundle `GRHReadableT051` of this split); `GRHReadable.New.integralOff`, `GRHReadable.New.ratToPlaces` and `GRHReadable.New.Filling.ratIntegralOff` (definitions bundle `GRHReadableT053` of this split); `GRHReadable.New.Filling.BesselCoord` and `GRHReadable.New.Filling.besselFn` (definitions bundle `GRHReadableT065` of this split); `GRHReadable.New.Floors.PlaceData.groupMeasure` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Filling.IsAdmissible` (definitions bundle `GRHReadableT080` of this split); `GRHReadable.New.Floors.PlaceData.headDensity` (definitions bundle `GRHReadableT082` of this split); `GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.Floors.PlaceData.congruenceSubgroup` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Filling.IsFillingData`, `GRHReadable.New.Filling.IsIntegralOff` and `GRHReadable.New.Filling.cosetAmplitude` (definitions bundle `GRHReadableT138` of this split); `GRHReadable.New.Filling.toPlaces`, `GRHReadable.New.Floors.instFintypeCosets`, `GRHReadable.New.Floors.PlaceData.IntermediateGroup`, `GRHReadable.New.Floors.PlaceData.fiberPairing` and `GRHReadable.New.Floors.PlaceData.IntermediateGroup.Cosets` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` and `GRHReadable_New_Filling_IsFillingData_sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_7c.hex_c3.Def_GRHReadableT138
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.Exchange.instCompactSpaceSubtypeGMemSubgroupMaxCompact _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Parameters.instWeilDataE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsStarNormalMatrixValValGeneralLinearGroupMemSubgroupUOfNat _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceComplexPoint _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.NNReal end GRHReadable.NNReal
namespace GRHReadable.New.CoordChange end GRHReadable.New.CoordChange
namespace GRHReadable.New.Floors end GRHReadable.New.Floors
namespace GRHReadable.New.Floors.FloorGroups end GRHReadable.New.Floors.FloorGroups
namespace GRHReadable.New.Floors.IntegralPlace end GRHReadable.New.Floors.IntegralPlace
namespace GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData end GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData
namespace GRHReadable.Set end GRHReadable.Set
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Filling

open _root_.NumberField _root_.GRHReadable.MeasureTheory _root_.MeasureTheory _root_.GRHReadable.Matrix _root_.Matrix _root_.ENNReal _root_.GRHReadable.NNReal _root_.NNReal _root_.Fintype _root_.Filter _root_.Topology _root_.GRHReadable.New.Floors _root_.GRHReadable.New.Floors.FloorGroups _root_.GRHReadable.Set _root_.Set _root_.NumberField.Set _root_.OpenAddSubgroup _root_.GRHReadable.Finset _root_.Finset _root_.Set.Finset _root_.Complex _root_.GRHReadable.New.Floors.IntegralPlace _root_.GRHReadable.New.CoordChange _root_.GRHReadable.New.Floors.IntegralPlace.IsLargeLatticeData _root_.ComplexOrder

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable]

variable [ok : S.IsAdmissible] [Fact (↑S.ideleM⁻¹ ∈ integralOff T)]

section Level

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

lemma IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing [WeilData E]
    (hF : S.IsFillingData T F) {side : FullOrCut}
    {Z : F.IntermediateGroup} {ι J : Type} [Fintype ι] [Fintype J] {c c' : ι → S.Classes}
    {γ : ι → S.G E} {n : ι → S.latticeStabilizer}
    (h_inj : (fun i : ι ↦ (c' i, S.reduction (n i), γ i)).Injective)
    (h_leftClass : ∀ i k : ι, c i = c k)
    (hγ : ∀ i : ι, γ i ∈ floorGroup 𝔰.ϱ)
    (h_tail : ∀ i k : ι, S.frameProducts (γ i) 𝔰.top 𝔰.top = S.frameProducts (γ k) 𝔰.top 𝔰.top)
    (h_col : ∀ (i k : ι) (l : 𝔰.κ),
      (γ i).val.val (𝔰.indexX₀ l) 𝔰.z = (γ k).val.val (𝔰.indexX₀ l) 𝔰.z)
    (hn : ∀ i : ι, S.toPlaces T (n i) ∈ Z.val)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (γ i)))
    {e : 𝔰.BesselIndex → LocProd T}
    (he : ∀ i : ι, orbitPoint 𝔰.top (S.toPlaces T (S.translateByClassReps (c i) (c' i) (γ i)))⁻¹ =
      e)
    {a : J → ℕ → Eˣ} {R : Matrix J J ℂ} (R_psd : R.PosSemidef) {ρ : J → ℝ} {w : ℝ}
    (hR : ∀ i : ι, R = .gram ℂ fun p : J ↦ ρ p • besselOrbitalIntegral volume
      (fun g : InfinitePlace E → 𝔰.G₁ ↦ .toLp 2 (S.besselFn side g))
      (S.ratToInf (weylElem 𝔰.ϱ (a p) * γ i)))
    (h_weight : ∀ p : J, ρ p * (F.headDensity 𝔰.ϱ (Units.map (ratToPlaces T) ∘ a p) 1).toReal = w)
    (h_head : ∀ p : J, ∀ l < 𝔰.ϱ,
      (a p l : E) ∈ ratIntegralOff T ∧ ((a p l)⁻¹ : Eˣ).val ∈ ratIntegralOff T) :
    let ω (p : J) : ℕ → (LocProd T)ˣ := Units.map (ratToPlaces T) ∘ a p
    F.measureH F.congruenceSubgroup * (F.groupMeasure F.congruenceSubgroup ^ 2 * card Z.Cosets) *
        ∑ i : ι, .ofReal (w ^ 2 * ‖∑ p : J, S.cosetAmplitude side (c i) (S.reduction (n i)) (c' i)
          (weylElem 𝔰.ϱ (a p) * γ i)‖ ^ 2) ≤
      .ofReal (∑ p : J, ∑ q : J, R p q * F.fiberPairing Z (ω p) (ω q) e).re := by
  sorry

end Level

end New.Filling
end GRHReadable
end
