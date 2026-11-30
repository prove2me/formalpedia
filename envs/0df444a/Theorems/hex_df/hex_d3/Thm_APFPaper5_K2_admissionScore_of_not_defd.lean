-- Prove2me | Theorems.hex_df.hex_d3.Thm_APFPaper5_K2_admissionScore_of_not_defd
-- name    : APFPaper5.K2.admissionScore_of_not_defd
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:29:56.037882+00:00
-- url     : https://prove2.me/theorems/dfd3f2cb-ed64-4842-a4c5-6169d2316ef6
-- title:
--   admissionScore of not defd
-- statement:
--   Result: admissionScore of not defd. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem admissionScore_of_not_defd (Defd : (g : Context) → Raw g → WordFrom Frag g → Prop)
--       (g : Context) (w : WordFrom Frag g) (x : Raw g) (h : ¬ Defd g x w) :
--       admissionScore Defd g w x = 0
--   ```
--
--   Module context and limits: Theorems concern supplied admission, value and score data; ZeroConvention is retained where used. Point separation is built into ReadoutEq and does not prove separation of linear combinations, physical readout coverage, a finite-dimensional algebra or an adjoint.
--
--   Source scope parameters:
--
--   ```lean
--   universe uC uF uX uV uR uI
--   variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
--     {Val : Type uV}
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_closed_boundary_on_words:311; pullbacks v39; source SHA-256 53befb18d62f4f7ca23091d8275015586b7d38d3cc263a68544f0abab264b9e5']

import Definitions.hex_4c.hex_f2.Def_APFPaper5_K2_closed_boundary_on_words_Vocabulary
import Definitions.hex_e1.hex_94.Def_APFPaper5_K2_ClosedBoundary
import Theorems.hex_a7.hex_6f.Thm_APFPaper1_Continuation_contextEq_sandwich
import Theorems.hex_6b.hex_08.Thm_APFPaper1_Continuation_contextEq_sandwich_all
import Theorems.hex_09.hex_3f.Thm_APFPaper1_Continuation_contextEq_all_of_ambientHeredity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.K2
end APFPaper5.K2
open APFPaper5
open APFPaper5.K2
universe uC uF uX uV uR uI
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {Val : Type uV}

/-! ### The classes multiply -/



















/-! ### The word admitted nowhere is the zero -/













/-! ### Words that differ are told apart by a completed word -/











/-! ### The combinations no score can see -/







/-! ### The admission score -/

theorem APFPaper5.K2.admissionScore_of_not_defd (Defd : (g : Context) → Raw g → WordFrom Frag g → Prop)
    (g : Context) (w : WordFrom Frag g) (x : Raw g) (h : ¬ Defd g x w) :
    admissionScore Defd g w x = 0 := by sorry
