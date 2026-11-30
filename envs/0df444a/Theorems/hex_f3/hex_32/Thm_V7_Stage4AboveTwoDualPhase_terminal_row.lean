-- Prove2me | Theorems.hex_f3.hex_32.Thm_V7_Stage4AboveTwoDualPhase_terminal_row
-- name    : V7.Stage4AboveTwoDualPhase.terminal_row
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:09.423075+00:00
-- url     : https://prove2.me/theorems/f332df95-2d45-4c09-a9a0-71066451408f
-- title:
--   Stage4 Above Two Dual Phase: terminal row
-- statement:
--   The Stage4 Above Two Dual Phase construction uses the terminal row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean#L14-L97
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/DualEnergy.lean#L14-L97

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage4AboveTwoDualPhase

theorem V7.Stage4AboveTwoDualPhase.terminal_row (n : ℕ) (hn : 1 ≤ n)
    (u dw : ScalarSeq) (alpha c b : ScalarMatrix)
    (hcoeff : AboveCoefficientAssumptions n u dw alpha c b)
    (G r : VectorSeq d)
    (hr0 : r 0 = -(b n n) • G 0)
    (hr : ∀ k < n,
      r (k + 1) = r k -
        weightedSum (k + 2) (fun i ↦ b (n - i) (n - 1 - k)) G) :
    r n = G n := by sorry
