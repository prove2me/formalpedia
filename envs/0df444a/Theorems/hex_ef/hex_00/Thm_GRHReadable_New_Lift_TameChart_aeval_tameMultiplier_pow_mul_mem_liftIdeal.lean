-- Prove2me | Theorems.hex_ef.hex_00.Thm_GRHReadable_New_Lift_TameChart_aeval_tameMultiplier_pow_mul_mem_liftIdeal
-- name    : GRHReadable.New.Lift.TameChart.aeval_tameMultiplier_pow_mul_mem_liftIdeal
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:51:15.52241+00:00
-- url     : https://prove2.me/theorems/ef009e32-a140-5150-bcdc-1c53acf2cc06
-- title:
--   GRHReadable.New.Lift.TameChart.aeval_tameMultiplier_pow_mul_mem_liftIdeal: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.Lift.FrobGroup.GRHReadable.New.Lift.KummerChart.GRHReadable.New.Lift.KummerChart.JumpLattice.GRHReadable.New.Lift.KummerChart.PairingSide.GRHReadable.New.PairingSide.GRHReadable.New.Period.GRHReadable.Polynomial.GRHReadable.TensorProduct.GRHReadable.New.Lift.TameChart`, with `open GRHReadable`, `open _root_.GRHReadable.New.Lift.KummerChart _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial _root_.LinearMap _root_.GRHReadable.New.PairingSide _root_.GRHReadable.New.Lift.KummerChart.PairingSide _root_.algebraMap`, `open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct`):
--
--   ```lean
--   lemma aeval_tameMultiplier_pow_mul_mem_liftIdeal {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
--       {d : TameChart Γ} {O : d.Coeffs} {Q : ℤ_[p][X]} {S : d.PairingSide O}
--       (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0) (hQ_one : Q.eval 1 = 0)
--       {r t k : ℕ} {i : d.Letter} (h_mem : p ^ t * d.z.val ^ (k + 1) ∈ S.liftIdeal r 0 i) :
--       algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) ∈
--         S.liftIdeal r 0 i
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ThePrime`, `GRHReadable.New.Period.Ainf` and `GRHReadable.New.Period.OFlat` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Lift.WittFq`, `GRHReadable.New.Lift.flatFq`, `GRHReadable.New.Lift.instAlgebraWittFqAinf`, `GRHReadable.New.Period.Bmax`, `GRHReadable.New.Period.instAlgebraBmaxOfBPlus`, `GRHReadable.New.Period.instAlgebraPadicIntWittVector_solutions`, `GRHReadable.New.Lift.Chart.S`, `GRHReadable.New.Lift.Chart` and `GRHReadable.New.Lift.Chart.z` (definitions bundle `GRHReadableT007` of this split); `GRHReadable.New.Period.GroupOverGp` (definitions bundle `GRHReadableT014` of this split); `GRHReadable.New.Period.linearFrob` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.PadicIntegerRing` (definitions bundle `GRHReadableT036` of this split); `GRHReadable.New.Lift.KummerChart` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.Lift` (definitions bundle `GRHReadableT059` of this split); `GRHReadable.New.Lift.GalLattice` (definitions bundle `GRHReadableT066` of this split); `GRHReadable.New.Lift.KummerChart.Coeffs`, `GRHReadable.New.Lift.KummerChart.Letter` and `GRHReadable.New.Lift.KummerChart.JumpLattice` (definitions bundle `GRHReadableT081` of this split); `GRHReadable.New.Lift.TameChart`, `GRHReadable.New.Lift.KummerChart.PairingSide` and `GRHReadable.New.Lift.KummerChart.PairingSide.extensionLattice` (definitions bundle `GRHReadableT106` of this split); `GRHReadable.New.Lift.KummerChart.PairingSide.liftIdeal` (definitions bundle `GRHReadableT124` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_b8.hex_b8.Def_GRHReadableT124

section

attribute [-instance] _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Parameters.instCommGroupΦ _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.Period.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHReadable.New.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsAbsIntegrallyClosedProdRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.PadicTest.isLocalization_genericRing _root_.GRHReadable.New.Variety.PerfectLine.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.hasCoveringPoints_padic _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instAlgebraPadicComplex_solutions _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instCoeSortCrysTestType _root_.GRHReadable.New.Variety.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instFlatAmaxBmax _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHReadable.New.Variety.instFullPadicTestCommAlgOFlatTilt _root_.GRHReadable.New.Variety.instGeometricallyReducedOfSmooth_solutions _root_.GRHReadable.New.Variety.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.Variety.instPerfectRingCarrierObjCommAlg _root_.GRHReadable.New.fintypeLinearHom _root_.GRHReadable.New.instAlgebraPointFn _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeRingChar_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instIsIsoSchemeLeftOfOver_solutions _root_.GRHReadable.New.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHReadable.New.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHReadable.New.isProper_pi _root_.GRHReadable.instFlatFromSpecStalk_solutions _root_.GRHReadable.New.instIsScalarTowerIntGradeZero
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New.Lift.FrobGroup end GRHReadable.New.Lift.FrobGroup
namespace GRHReadable.New.Lift.KummerChart end GRHReadable.New.Lift.KummerChart
namespace GRHReadable.New.Lift.KummerChart.JumpLattice end GRHReadable.New.Lift.KummerChart.JumpLattice
namespace GRHReadable.New.Lift.KummerChart.PairingSide end GRHReadable.New.Lift.KummerChart.PairingSide
namespace GRHReadable.New.PairingSide end GRHReadable.New.PairingSide
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
namespace GRHReadable.TensorProduct end GRHReadable.TensorProduct
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Lift

section TameKiller

open _root_.GRHReadable.New.Lift.KummerChart _root_.GRHReadable.New.Lift.KummerChart.JumpLattice _root_.GRHReadable.New.Period _root_.WittVector _root_.Submodule _root_.GRHReadable.New.Lift.FrobGroup _root_.Module _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Polynomial _root_.Polynomial _root_.LinearMap _root_.GRHReadable.New.PairingSide _root_.GRHReadable.New.Lift.KummerChart.PairingSide _root_.algebraMap

namespace TameChart

open scoped _root_.GRHReadable.TensorProduct _root_.TensorProduct

lemma aeval_tameMultiplier_pow_mul_mem_liftIdeal {p : ℕ} [ThePrime p] [Γ : GroupOverGp p]
    {d : TameChart Γ} {O : d.Coeffs} {Q : ℤ_[p][X]} {S : d.PairingSide O}
    (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0) (hQ_one : Q.eval 1 = 0)
    {r t k : ℕ} {i : d.Letter} (h_mem : p ^ t * d.z.val ^ (k + 1) ∈ S.liftIdeal r 0 i) :
    algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) ∈
      S.liftIdeal r 0 i := by
  sorry

end TameChart

end TameKiller

end New.Lift
end GRHReadable
end
