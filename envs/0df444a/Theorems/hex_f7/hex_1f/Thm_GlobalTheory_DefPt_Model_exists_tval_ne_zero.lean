-- Prove2me | Theorems.hex_f7.hex_1f.Thm_GlobalTheory_DefPt_Model_exists_tval_ne_zero
-- name    : GlobalTheory.DefPt.Model.exists_tval_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:21:13.233134+00:00
-- url     : https://prove2.me/theorems/f71fdbb6-f079-5544-bf82-ac7dc49f8525
-- title:
--   Model: exists tval ne zero
-- statement:
--   The Model construction uses the exists tval ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L142-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean#L142-L148

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefPt GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}

theorem GlobalTheory.DefPt.Model.exists_tval_ne_zero (la : Fin n → ℕ) (h : Antitone la) :
    ∃ x : TIdx (fun _ : Unit => la) → ℚ, tval (fun _ : Unit => la) x (fun _ => 1) = 1 := by sorry
