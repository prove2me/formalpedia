-- Prove2me | Theorems.hex_e8.hex_88.Thm_GRHReadable_New_Data_isOrthogonalToFalseLifts_comparisonOp
-- name    : GRHReadable.New.Data.isOrthogonalToFalseLifts_comparisonOp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:17:32.714264+00:00
-- url     : https://prove2.me/theorems/e8882ef1-94af-55af-b179-7f67c5dcafb1
-- title:
--   GRHReadable.New.Data.isOrthogonalToFalseLifts_comparisonOp: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Function.GRHReadable.Matrix.GRHReadable.New.DescentPair.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Rows.GRHReadable.New.Selmer.GRHReadable.New.Space.GRHReadable.New.«GL».GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.IsAlgClosed _root_.Module _root_.Matrix.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.Rows`, `open _root_.LinearMap _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Selmer _root_.IsUltrametricDist`, `open scoped _root_.ComplexOrder`):
--
--   ```lean
--   lemma isOrthogonalToFalseLifts_comparisonOp {P : Parameters} {D : Data P} {j : D.LiftIndex}
--       {ϑ : D.Twist} (z : (D.goodLift ϑ j).range) :
--       IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
--         (comparisonOp j ϑ z)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.CMType` and `GRHReadable.New.Space` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.typeKernel` (definitions bundle `GRHReadableT048` of this split); `GRHReadable.New.Space.Form` (definitions bundle `GRHReadableT077` of this split); `GRHReadable.New.Parameters.instWeilDataE` (definitions bundle `GRHReadableT078` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.RowIndex` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.instNormedAddCommGroupLevelForm` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.Data.descentPair`, `GRHReadable.New.Data.e₀`, `GRHReadable.New.Data.goodForms`, `GRHReadable.New.Data.paramW`, `GRHReadable.New.Data.principalForms`, `GRHReadable.New.Data.signsW` and `GRHReadable.New.Data.spaceW` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.IsOrthogonalToFalseLifts` and `GRHReadable.New.LevelPlaces.instInnerProductSpaceComplexLevelForm` (definitions bundle `GRHReadableT145` of this split); `GRHReadable.New.Data.goodLift` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.comparisonOp` (definitions bundle `GRHReadableT186` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.heightLe_liftDeterminant_ratio` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_10.hex_a1.Def_GRHReadableT186

section

attribute [-instance] _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Function end GRHReadable.Function
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.New.Space end GRHReadable.New.Space
namespace GRHReadable.New.«GL» end GRHReadable.New.«GL»
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.NumberField _root_.GRHReadable.Function _root_.Function _root_.ComplexConjugate _root_.IsAlgClosed _root_.Module _root_.Matrix.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.New.DescentPair _root_.GRHReadable.New.Rows
open _root_.LinearMap _root_.GRHReadable.New.Space _root_.GRHReadable.New.«GL» _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.GRHReadable.New.Selmer _root_.IsUltrametricDist
open scoped _root_.ComplexOrder

lemma isOrthogonalToFalseLifts_comparisonOp {P : Parameters} {D : Data P} {j : D.LiftIndex}
    {ϑ : D.Twist} (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (comparisonOp j ϑ z) := by
  sorry

end New.Data
end GRHReadable
end
