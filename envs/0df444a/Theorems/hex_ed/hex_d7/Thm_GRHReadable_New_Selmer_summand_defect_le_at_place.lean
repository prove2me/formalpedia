-- Prove2me | Theorems.hex_ed.hex_d7.Thm_GRHReadable_New_Selmer_summand_defect_le_at_place
-- name    : GRHReadable.New.Selmer.summand_defect_le_at_place
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:09:29.965363+00:00
-- url     : https://prove2.me/theorems/edd7d110-e7a3-5489-a643-b4557e6141e1
-- title:
--   GRHReadable.New.Selmer.summand_defect_le_at_place: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Nat.GRHReadable.New.GRHReadable.New.CoeffRing.GRHReadable.New.Data.GRHReadable.New.Lift.GRHReadable.New.Period.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.New.CoeffRing _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.NeZero _root_.NumberField _root_.GRHReadable.New.Data _root_.GRHReadable.Finset _root_.Finset`):
--
--   ```lean
--   lemma New.Selmer.summand_defect_le_at_place {P : Parameters} {ℓ : ℕ} {Γ : Type} {D : Data P}
--       [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
--       {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
--       (h_weights : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
--       ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
--         ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
--           {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
--           (_h_tame_or_crystalline : (∃ n : Fin 2, ℓ = D.levelPrime n ∧
--               ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
--             (F = ⊤ ∧ K = ⊥))
--           (_h_class_jump : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ,
--             ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0)
--           (_h_jumps : ∀ (i : Option (Fin t)) (g : Gp ℓ), HasJumps (L i).ρ (coefficientEmbedding O g)
--             (i.elim (J (complexEmbeddingOf e g)) fun c : Fin t ↦ {↑c}))
--           (_h_rank : finrank O (L none) = r) (c : Option (Fin t)) (_h_mem : InClass F K U (L c)),
--           O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
--             𝒥.toGp.range.index *
--               ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ)))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Gp` and `GRHReadable.New.ThePrime` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Period.OverGp` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.Selmer.IsCompletionGroup` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.Period.IsWeilPair` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.CoeffRing` (definitions bundle `GRHReadableT032` of this split); `GRHReadable.New.PadicIntegerRing` and `GRHReadable.New.Period.jump` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Period.HasJumps` (definitions bundle `GRHReadableT053` of this split); `GRHReadable.New.Lift.GalLattice` and `GRHReadable.New.Lift.InClass` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.CoeffRing.normLength` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Lift.dualDefect` and `GRHReadable.New.Lift.GalLattice.tateDual` (definitions bundle `GRHReadableT089` of this split); `GRHReadable.New.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars` (definitions bundle `GRHReadableT093` of this split); `GRHReadable.New.Lift.IsTameType` (definitions bundle `GRHReadableT105` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Selmer.complexEmbeddingOf` (definitions bundle `GRHReadableT156` of this split); `GRHReadable.New.Selmer.IsMainSummandWeights`, `GRHReadable.New.Selmer.coefficientEmbedding` and `GRHReadable.New.Selmer.defectBound` (definitions bundle `GRHReadableT167` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.eventually_exists_inClass_sum_dualDefect_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_df.hex_80.Def_GRHReadableT167

section

attribute [-instance] _root_.GRHReadable.New.Data.hasWeight_liftChar _root_.GRHReadable.New.Data.instCoeTwistTameChar _root_.GRHReadable.New.Data.instFactPrimeN _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Data.instHasLogBoundCastRealWeightHAddLogBIteEqBoolTrueOfNatNegLogX₁ _root_.GRHReadable.New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue _root_.GRHReadable.New.Data.instHasLogLowerCastRealLiftWeightOfWeight _root_.GRHReadable.New.Data.instHasLogLowerCastRealNHMulOfNatLogB _root_.GRHReadable.New.Data.instOneTwist _root_.GRHReadable.New.Data.isConjApart_chosenPlace _root_.GRHReadable.New.Data.isLevel_levelX _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Patching.instAlgebraEllAdicIntegersComplex _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instFinitePadicCarrierObjOppositeOverSchemeSpecModuleCatEllAdicCohomΩOp _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.CoeffRing end GRHReadable.New.CoeffRing
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.Lift end GRHReadable.New.Lift
namespace GRHReadable.New.Period end GRHReadable.New.Period
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section OnePlaceDefect

open _root_.GRHReadable.New _root_.GRHReadable.New.Period _root_.GRHReadable.New.Lift _root_.GRHReadable.New.CoeffRing _root_.Module _root_.GRHReadable.Nat _root_.Nat _root_.NeZero _root_.NumberField _root_.GRHReadable.New.Data _root_.GRHReadable.Finset _root_.Finset

lemma New.Selmer.summand_defect_le_at_place {P : Parameters} {ℓ : ℕ} {Γ : Type} {D : Data P}
    [hp : ThePrime ℓ] [PadicIso ℓ] [Group Γ] [𝒥 : OverGp Γ ℓ] [TopologicalSpace Γ]
    {e : D.E →+* PadicAlgCl ℓ} {r t : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (h_weights : IsMainSummandWeights D r t J) (h_group : IsCompletionGroup e 𝒥.toGp) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
        (_h_tame_or_crystalline : (∃ n : Fin 2, ℓ = D.levelPrime n ∧
            ∀ s : Γ, IsWeilPair (𝒥.toGp s) 0 → IsTameType ℓ D.r ((D.r + D.t) * D.r) (K s)) ∨
          (F = ⊤ ∧ K = ⊥))
        (_h_class_jump : ∀ γ : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∀ u ∈ U γ,
          ∃ i : Option (Fin t), jump (L i).ρ γ u ≠ 0)
        (_h_jumps : ∀ (i : Option (Fin t)) (g : Gp ℓ), HasJumps (L i).ρ (coefficientEmbedding O g)
          (i.elim (J (complexEmbeddingOf e g)) fun c : Fin t ↦ {↑c}))
        (_h_rank : finrank O (L none) = r) (c : Option (Fin t)) (_h_mem : InClass F K U (L c)),
        O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
          𝒥.toGp.range.index *
            ↑(finrank O (L c) * (defectBound D ℓ / (if c = none then 1 else D.t : ℕ))) := by
  sorry

end OnePlaceDefect
end GRHReadable
end
