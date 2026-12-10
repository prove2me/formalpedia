-- Prove2me | Theorems.hex_eb.hex_c2.Thm_GRHReadable_New_Rows_hyperplaneSum_apply_eq_zero
-- name    : GRHReadable.New.Rows.hyperplaneSum_apply_eq_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:01:42.945483+00:00
-- url     : https://prove2.me/theorems/ebc2cb91-0d6c-5651-a50f-7184604a558e
-- title:
--   GRHReadable.New.Rows.hyperplaneSum_apply_eq_zero: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.MeasureTheory.GRHReadable.New.Data.GRHReadable.New.DescentPair.GRHReadable.New.LevelPlaces.GRHReadable.New.WeilData.GRHReadable.New.Rows`, with `open GRHReadable`, `open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory`, `open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair`, `open scoped _root_.Classical in`):
--
--   ```lean
--   lemma hyperplaneSum_apply_eq_zero {Ξ : (D.descentPair ϑ j).FormV}
--       (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range) (i : (D.descentPair ϑ j).ChosenIndex)
--       (v : ∀ k : (D.descentPair ϑ j).ChosenIndex,
--         D.RowIndex → ResField ((D.descentPair ϑ j).chosenPlace k)) (hv : v i ≠ 0) :
--       (D.descentPair ϑ j).formAction.asAlgebraHom
--         (piTensorElem fun k : (D.descentPair ϑ j).ChosenIndex ↦
--           hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)) Ξ =
--             0
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.ResField` and `GRHReadable.New.instFiniteResField` (definitions bundle `GRHReadableT000` of this split); `GRHReadable.New.Shape.MiddleIndex` and `GRHReadable.New.Shape` (definitions bundle `GRHReadableT001` of this split); `GRHReadable.New.CMType` (definitions bundle `GRHReadableT005` of this split); `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.piTensorElem` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.Parameters.instCMTypeE` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.hyperplaneSum` (definitions bundle `GRHReadableT028` of this split); `GRHReadable.New.LevelPlaces` (definitions bundle `GRHReadableT107` of this split); `GRHReadable.New.Data`, `GRHReadable.New.Data.E`, `GRHReadable.New.Data.InitIndex`, `GRHReadable.New.Data.RowIndex`, `GRHReadable.New.Data.n`, `GRHReadable.New.Data.shape` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.descentResidueLevel`, `GRHReadable.New.DescentPair.FormV`, `GRHReadable.New.DescentPair.columnCount`, `GRHReadable.New.DescentPair.detExp`, `GRHReadable.New.DescentPair`, `GRHReadable.New.DescentPair.residueLevelChar` and `GRHReadable.New.LevelPlaces.ChosenGL` (definitions bundle `GRHReadableT127` of this split); `GRHReadable.New.Data.LiftIndex`, `GRHReadable.New.Data.Twist`, `GRHReadable.New.Data.descentPair` and `GRHReadable.New.Data.e₀` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.DescentPair.formAction` and `GRHReadable.New.DescentPair.groupAlgAction` (definitions bundle `GRHReadableT145` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Rows.isOrthogonalToFalseLifts_glue_periodLift` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_5c.hex_e6.Def_GRHReadableT144
import Definitions.hex_1e.hex_3b.Def_GRHReadableT145

section

attribute [-instance] _root_.GRHReadable.New.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHReadable.New.ThetaTori.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHReadable.New.ThetaTori.PeriodMap.isAppellHumbert_periodLattice _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.MeasureTheory end GRHReadable.MeasureTheory
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.DescentPair end GRHReadable.New.DescentPair
namespace GRHReadable.New.LevelPlaces end GRHReadable.New.LevelPlaces
namespace GRHReadable.New.WeilData end GRHReadable.New.WeilData
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Rows

open _root_.GRHReadable.Finset _root_.Finset _root_.Real _root_.ComplexConjugate _root_.GRHReadable.New.Data _root_.GRHReadable.New.WeilData _root_.Submodule _root_.Function.Embedding _root_.GRHReadable.MeasureTheory _root_.MeasureTheory

open _root_.LinearMap _root_.Fintype _root_.GRHReadable.New.LevelPlaces _root_.GRHReadable.New.DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)

open scoped _root_.Classical in
lemma hyperplaneSum_apply_eq_zero {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range) (i : (D.descentPair ϑ j).ChosenIndex)
    (v : ∀ k : (D.descentPair ϑ j).ChosenIndex,
      D.RowIndex → ResField ((D.descentPair ϑ j).chosenPlace k)) (hv : v i ≠ 0) :
    (D.descentPair ϑ j).formAction.asAlgebraHom
      (piTensorElem fun k : (D.descentPair ϑ j).ChosenIndex ↦
        hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)) Ξ =
          0 := by
  sorry

end New.Rows

end
end GRHReadable
end
