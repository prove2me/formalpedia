-- Prove2me | Theorems.hex_ea.hex_05.Thm_GlobalTheory_CountBridge_fdegOf_eq_of_isFdeg
-- name    : GlobalTheory.CountBridge.fdegOf_eq_of_isFdeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:36:09.972239+00:00
-- url     : https://prove2.me/theorems/ea05bfbc-4a87-5a17-b569-ef45a4d8fa78
-- title:
--   Count Bridge: fdeg Of eq of is Fdeg
-- statement:
--   The Count Bridge construction uses the fdeg Of eq of is Fdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryAutomorphicCountingUnbundled.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryAutomorphicCountingUnbundled.lean#L11-L28

import Mathlib
import Definitions.hex_fa.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_LatticeCountingTheorem
import Definitions.hex_58.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardPrimesOverEqFinrankOfAbsNormEqOfNotMemSqStatement
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_50.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAutomorphicCountingUnbundled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CountBridge

theorem GlobalTheory.CountBridge.fdegOf_eq_of_isFdeg {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (μ : Measure (Formalism.REAL.UJ ε))
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (d : ℝ) (hd : IsFdeg μ σ d) (w : H) (hw : ‖w‖ = 1) :
    fdegOf μ σ w = d := by sorry
