-- Prove2me | Theorems.hex_fe.hex_bb.Thm_GRHReadable_New_exists_baseChange_hasLabel
-- name    : GRHReadable.New.exists_baseChange_hasLabel
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:38.701534+00:00
-- url     : https://prove2.me/theorems/febb0cb1-15e0-5904-9f2f-864505595aa7
-- title:
--   GRHReadable.New.exists_baseChange_hasLabel: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Function.GRHReadable.Representation.GRHReadable.New`, with `open GRHReadable`, `open _root_.NumberField _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.FiniteField _root_.Module _root_.SemidirectProduct _root_.algebraMap`):
--
--   ```lean
--   lemma exists_baseChange_hasLabel [HasPrimitiveRoot5040 E'] {κ : Weight E}
--       {f : Gf E n → WeylIndex n κ.1 → ℂ} (hf : f ∈ (stdSpace E n).forms κ)
--       (hΞ : IsChar (Ξ.evalGL (n := n))) {Ξ' : Hall (ResField u)} (h_shintani : Lift ℕ Ξ Ξ')
--       (h_label : HasLabel f hw Ξ.evalGL) :
--       ∃ f' ∈ (stdSpace E' n).forms κ.baseChange, ∃ P : FinPlace E' → Polynomial ℂ,
--         IsEigenform f' P ∧ IsWeakBaseChange μ {w} f f' ∧ HasLabel f' hu Ξ'.evalGL
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.LocField`, `GRHReadable.New.ResField`, `GRHReadable.New.instInvolutiveStarFinPlace` and `GRHReadable.New.𝔸f` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.CMType`, `GRHReadable.New.locIdele`, `GRHReadable.New.stdSpace` and `GRHReadable.New.FinPlace.below` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.HasPrimitiveRoot5040` (definitions bundle `GRHReadableT006` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Hall` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.Hall.evalGL` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsChar` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.Lift` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.Weight` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.HasLabel` (definitions bundle `GRHReadableT073` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.CMTypeOver` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.IsEigenform` and `GRHReadable.New.IsStep` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.Weight.baseChange` (definitions bundle `GRHReadableT116` of this split); `GRHReadable.New.IsWeakBaseChange` (definitions bundle `GRHReadableT139` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.GaloisRep.Attached.isLabelledAt` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_32.hex_73.Def_GRHReadableT073
import Definitions.hex_b7.hex_0a.Def_GRHReadableT139

section

attribute [-instance] _root_.GRHReadable.New.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHReadable.New.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumComp _root_.GRHReadable.New.Exchange.instIsBaseAdaptedSumRemovePlanes _root_.GRHReadable.New.Exchange.instIsStarStable𝔸ClosureIntegers _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.isClosed_besselGroup _root_.GRHReadable.New.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.PEL.instFiniteSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.Parameters.instCMTypeE _root_.GRHReadable.New.Parameters.instHasPrimitiveRoot5040E _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCoeFunFormForallGComplex _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.Space.instInnerProductSpaceComplexForm _root_.GRHReadable.New.Space.instNormedAddCommGroupForm _root_.GRHReadable.New.Space.peterssonCore _root_.GRHReadable.New.ThetaObject.smoothOfRelativeDimension _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.ThetaTori.ThetaTorus.instModuleRingOfIntegersSubtypeAdelicTorsionFinRankMemAddSubgroupDualTorsion _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_pow _root_.GRHReadable.New.WeilData.hasWeight_upsilonU1_zpow _root_.GRHReadable.New.WeilData.upsilonU1_hasWeight _root_.GRHReadable.New.instCMTypeOverSubtypeΩMemIntermediateFieldStepField _root_.GRHReadable.New.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsFullRankLatticeForallProdInfinitePlaceComplexRealLattice _root_.GRHReadable.New.instIsOpenUnitsLocProd _root_.GRHReadable.New.instStarRingLocProd _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Representation end GRHReadable.Representation
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

open _root_.NumberField _root_.GRHReadable.Representation _root_.Representation _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.FiniteField _root_.Module _root_.SemidirectProduct _root_.algebraMap

attribute [local instance low] Fintype.ofFinite

variable {E E' n : Type} [Field E] [CMType E] [Field E'] [Fintype n] [DecidableEq n]
  {w : FinPlace E}

variable [Algebra E E'] [CMTypeOver E E'] {u : FinPlace E'}
  {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep E' μ]
  (hw : star w ≠ w) (hu : star u ≠ u)
  (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = w ↔ u' = u)
  (hμ_trivial : ∀ x : (LocField w)ˣ, μ (locIdele w x) = 1) [Algebra (ResField w) (ResField u)]
  (h_residue : ∀ x : 𝓞 E, ((x : ResField w) : ResField u) = (x : 𝓞 E'))
  (h_degree : finrank (ResField w) (ResField u) = finrank E E') {Ξ : Hall (ResField w)}

include h_unique hμ_trivial h_residue h_degree

lemma exists_baseChange_hasLabel [HasPrimitiveRoot5040 E'] {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hf : f ∈ (stdSpace E n).forms κ)
    (hΞ : IsChar (Ξ.evalGL (n := n))) {Ξ' : Hall (ResField u)} (h_shintani : Lift ℕ Ξ Ξ')
    (h_label : HasLabel f hw Ξ.evalGL) :
    ∃ f' ∈ (stdSpace E' n).forms κ.baseChange, ∃ P : FinPlace E' → Polynomial ℂ,
      IsEigenform f' P ∧ IsWeakBaseChange μ {w} f f' ∧ HasLabel f' hu Ξ'.evalGL := by
  sorry

end New
end GRHReadable
end
