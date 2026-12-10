-- Prove2me | Theorems.hex_dc.hex_4f.Thm_GRHReadable_New_Selmer_isRepOfType_of_hasProductLabel
-- name    : GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:01.878385+00:00
-- url     : https://prove2.me/theorems/dc4fbea4-5934-5c90-9a9b-7844a624dc16
-- title:
--   GRHReadable.New.Selmer.isRepOfType_of_hasProductLabel: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Matrix.GRHReadable.New.GaloisRep.GRHReadable.New.Period.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.NumberField _root_.NumberField.IsCMField _root_.NumberField.InfinitePlace _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period`):
--
--   ```lean
--   theorem isRepOfType_of_hasProductLabel {O : DescentPair D.E r n} {ϑ : D.Twist}
--       {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m}
--       {S : Set (FinPlace D.E)} {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
--       (h_setting : IsLiftSetting O d ϑ) {κ : Weight D.E}
--       {f : Gf D.E m → WeylIndex m κ.1 → ℂ} {s : ℕ} {H : FinPlace D.E → ℂ[X]}
--       (hf : f ∈ (stdSpace D.E m).forms κ) (h_eigen : IsEigenform f H) (hR : Attached H R)
--       (h_spherical : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
--         v ∉ (Set.range O.chosenPlace).conjClosure →
--           f ∈ sphericalAt (rightRegular ℂ (Gf D.E m) (WeylIndex m κ.1 → ℂ)) v)
--       {t : Fin s → ℕ}
--       (h_prod : ∀ i : O.ChosenIndex,
--         HasProductLabel f (O.isConjApart_chosenPlace.star_ne i i)
--           (faithfulChar (ResField (O.chosenPlace i))) (card r) (c i) 1 t)
--       [Nonempty m] :
--       IsRepOfType O (card m) (jumps κ (card m))
--         (fun i : O.ChosenIndex ↦ c i * (X - 1) ^ (card m - card r)) S R
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.FinPlace`, `GRHReadable.New.Gf`, `GRHReadable.New.ResField`, `GRHReadable.New.ThePrime`, `GRHReadable.New.instFiniteResField` and `GRHReadable.New.rightRegular` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.PadicIso` and `GRHReadable.New.Ω` (definitions bundle `GRHReadableT002` of this split); `GRHReadable.New.stdSpace` and `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.WeylIndex` (definitions bundle `GRHReadableT008` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.Set.conjClosure` (definitions bundle `GRHReadableT013` of this split); `GRHReadable.New.EmbeddedNumberField` (definitions bundle `GRHReadableT015` of this split); `GRHReadable.New.IsConjApart` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.faithfulChar` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.faithfulChar_injective` (definitions bundle `GRHReadableT043` of this split); `GRHReadable.New.placesDividing` (definitions bundle `GRHReadableT046` of this split); `GRHReadable.New.CMFieldWithRoot5040` (definitions bundle `GRHReadableT049` of this split); `GRHReadable.New.Weight` (definitions bundle `GRHReadableT061` of this split); `GRHReadable.New.sphericalAt` (definitions bundle `GRHReadableT064` of this split); `GRHReadable.New.GalRep` (definitions bundle `GRHReadableT067` of this split); `GRHReadable.New.Space.forms` (definitions bundle `GRHReadableT076` of this split); `GRHReadable.New.IsEigenform` and `GRHReadable.New.jumps` (definitions bundle `GRHReadableT083` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.GaloisRep.Attached` (definitions bundle `GRHReadableT116` of this split); `GRHReadable.New.HasProductLabel` (definitions bundle `GRHReadableT124` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.E` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.DescentPair` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.LevelPlaces.isConjApart_chosenPlace` (definitions bundle `GRHReadableT128` of this split); `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Selmer.instCMFieldWithRoot5040E` and `GRHReadable.New.Selmer.placesAboveM` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Selmer.IsLiftSetting` and `GRHReadable.New.Selmer.IsRepOfType` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Selmer.exists_isMainSummand_descentPair` and `GRHReadable.New.Selmer.isRepOfType_normalisedRep` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.CriticalPair.instHasLogUpperCastRealZOfT _root_.GRHReadable.New.Data.fact_piM_pow_ne_zero _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Exchange.instDiscreteTopologySubtypeGMemSubgroupLineStabilizer _root_.GRHReadable.New.Exchange.isHaarMeasure_radicalHaar _root_.GRHReadable.New.Filling.instCountableSubtypeForallInfinitePlaceForallForallκComplexMemAddSubgroupColumnLattice _root_.GRHReadable.New.Filling.instCountableSubtypeGeneralLinearGroupBesselIndexMemSubgroupG _root_.GRHReadable.New.Filling.instFintypeClasses _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Grading.instCountableQuotientSubtypeMatrix𝔸MemAddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instIsTorsionFreeAinfAmbient _root_.GRHReadable.New.Lift.KummerChart.JumpLattice.instModulePadicIntSubtypeAmbientMemSubmoduleAinfSubalgebraWittFqFSKisinLoc _root_.GRHReadable.New.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHReadable.New.Lift.KummerChart.instFintypeLetter _root_.GRHReadable.New.Lift.KummerChart.instInvertiblePadicIntCastCardLetter _root_.GRHReadable.New.Lift.KummerChart.instMulSemiringActionSubtypeFrobGroupMemSubmonoidGalMonoidBdR _root_.GRHReadable.New.Lift.KummerChart.instOverGpSubtypeGMemSubgroupSubgroup _root_.GRHReadable.New.Lift.KummerChart.instSMulDistribClassSubtypeFrobGroupMemSubmonoidGalMonoidAinfBdR _root_.GRHReadable.New.Lift.instCoeSortGalLatticeType _root_.GRHReadable.New.Lift.instFinitePadicIntCarrier _root_.GRHReadable.New.Lift.instFreePadicIntCarrier _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.RelationSetting.finite_reductions _root_.GRHReadable.New.RelationSetting.finite_relations _root_.GRHReadable.New.Space.Splitting.instDiscreteTopologySubtypeGMemSubgroupRatStabilizer _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupLineStabilizer _root_.GRHReadable.New.instMulActionPlaceAboveLevel _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.isLevel_cutLevel_lineStabilizer
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Period end GRHReadable.New.Period
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Selmer

open _root_.NumberField _root_.NumberField.IsCMField _root_.NumberField.InfinitePlace _root_.GRHReadable.Matrix _root_.Matrix _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Fintype _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.New.Period

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n m : Type} [Fintype r] [DecidableEq r] [Fintype n] [Fintype m] [DecidableEq m]

theorem isRepOfType_of_hasProductLabel {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m}
    {S : Set (FinPlace D.E)} {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (h_setting : IsLiftSetting O d ϑ) {κ : Weight D.E}
    {f : Gf D.E m → WeylIndex m κ.1 → ℂ} {s : ℕ} {H : FinPlace D.E → ℂ[X]}
    (hf : f ∈ (stdSpace D.E m).forms κ) (h_eigen : IsEigenform f H) (hR : Attached H R)
    (h_spherical : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (Set.range O.chosenPlace).conjClosure →
        f ∈ sphericalAt (rightRegular ℂ (Gf D.E m) (WeylIndex m κ.1 → ℂ)) v)
    {t : Fin s → ℕ}
    (h_prod : ∀ i : O.ChosenIndex,
      HasProductLabel f (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (card r) (c i) 1 t)
    [Nonempty m] :
    IsRepOfType O (card m) (jumps κ (card m))
      (fun i : O.ChosenIndex ↦ c i * (X - 1) ^ (card m - card r)) S R := by
  sorry

end New.Selmer

end
end GRHReadable
end
