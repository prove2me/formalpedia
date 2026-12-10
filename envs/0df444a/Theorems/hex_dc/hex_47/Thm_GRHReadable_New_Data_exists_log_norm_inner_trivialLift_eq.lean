-- Prove2me | Theorems.hex_dc.hex_47.Thm_GRHReadable_New_Data_exists_log_norm_inner_trivialLift_eq
-- name    : GRHReadable.New.Data.exists_log_norm_inner_trivialLift_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:55:40.973264+00:00
-- url     : https://prove2.me/theorems/dc473e36-6050-5959-8b71-9600c1b6edce
-- title:
--   GRHReadable.New.Data.exists_log_norm_inner_trivialLift_eq: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.GRHReadable.New.LValueData.GRHReadable.New.Parameters.GRHReadable`, with `open GRHReadable`, `open _root_.Real _root_.Fintype _root_.GRHReadable.New _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.LValueData`):
--
--   ```lean
--   lemma New.Data.exists_log_norm_inner_trivialLift_eq {P : Parameters} (D : Data P) (n : Type)
--       [Fintype n] [DecidableEq n] (S : LevelPlaces D.E) (hS : IsEmpty S.TwistIndex) :
--       ∃ c : ℝ, ∀ (Y : LValueData D.E n) (k : ℕ), Y.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
--         inner ℂ Y.trivialLift Y.trivialLift ≠ 0 ∧
--         ∃ r : ℝ,
--           -(4 * D.f) ≤ r ∧
--           ((∀ τ : D.Φ, Y.rowLength τ = 0) → r ≤ 4 * D.f) ∧
--           log ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
--             c + r + ∑ τ : D.Φ, log (Y.rowLength τ).factorial
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E` and `GRHReadable.New.Data.Φ` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.LValueData`, `GRHReadable.New.Data.f`, `GRHReadable.New.LValueData.descentPair` and `GRHReadable.New.LValueData.trivialLift` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.heightLe_inv_ratio` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_1e.hex_3b.Def_GRHReadableT145

section

attribute [-instance] _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Floors.PlaceData.instSFiniteSubtypeGeneralLinearGroupBesselIndexMemSubgroupGFloorMeasure _root_.GRHReadable.New.Floors.PlaceData.isMulRightInvariant_groupMeasure _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Floors.instIsInvInvariantSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupUSplitGramMiddleGramOfNatHeisenbergMeasure _root_.GRHReadable.New.Floors.instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.sigmaFinite_G₁
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.Parameters end GRHReadable.New.Parameters
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

section AlgebraicPartConjugates

open _root_.Real _root_.Fintype _root_.GRHReadable.New _root_.GRHReadable.New.Parameters _root_.GRHReadable.New.LValueData

lemma New.Data.exists_log_norm_inner_trivialLift_eq {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (S : LevelPlaces D.E) (hS : IsEmpty S.TwistIndex) :
    ∃ c : ℝ, ∀ (Y : LValueData D.E n) (k : ℕ), Y.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
      inner ℂ Y.trivialLift Y.trivialLift ≠ 0 ∧
      ∃ r : ℝ,
        -(4 * D.f) ≤ r ∧
        ((∀ τ : D.Φ, Y.rowLength τ = 0) → r ≤ 4 * D.f) ∧
        log ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
          c + r + ∑ τ : D.Φ, log (Y.rowLength τ).factorial := by
  sorry

end AlgebraicPartConjugates

end
end GRHReadable
end
