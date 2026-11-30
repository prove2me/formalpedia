-- Prove2me | Theorems.hex_e3.hex_14.Thm_PositivityTheory_KB_StokesSlices_P_update
-- name    : PositivityTheory.KB.StokesSlices.P_update
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:12:42.160412+00:00
-- url     : https://prove2.me/theorems/e3140721-fa1a-52ce-bb16-d7fd939216a2
-- title:
--   Stokes Slices: P update
-- statement:
--   The Stokes Slices construction uses the P update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/PInsertNth.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/PInsertNth.lean#L49-L56

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.KB.StokesSlices.P_update {q : ℕ} (y : Fin (q + 2) → V) (t : Fin (q + 1) → ℝ) (i : Fin (q + 1)) (x : ℝ) :
    y 0 + ∑ j, (Function.update t i x) j • (y j.succ - y 0) =
      (y 0 + ∑ j, t j • (y j.succ - y 0)) + (x - t i) • (y i.succ - y 0) := by sorry
