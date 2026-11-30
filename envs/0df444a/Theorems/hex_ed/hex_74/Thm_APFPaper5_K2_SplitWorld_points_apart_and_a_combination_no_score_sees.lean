-- Prove2me | Theorems.hex_ed.hex_74.Thm_APFPaper5_K2_SplitWorld_points_apart_and_a_combination_no_score_sees
-- name    : APFPaper5.K2.SplitWorld.points_apart_and_a_combination_no_score_sees
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-16T15:59:40.1637+00:00
-- url     : https://prove2.me/theorems/ed74958b-93d1-42be-906c-89a9b990baf8
-- title:
--   points apart and a combination no score sees
-- statement:
--   Result: points apart and a combination no score sees. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem points_apart_and_a_combination_no_score_sees {Val : Type uV}
--       (value : (g : Unit) → WordFrom Frag g → Raw g → Val) :
--       (¬ ReadoutEq Defd value (word Letter.A) (word Letter.B) ∧
--         ¬ ReadoutEq Defd value (word Letter.A) (word Letter.Cc) ∧
--         ¬ ReadoutEq Defd value (word Letter.B) (word Letter.Cc)) ∧
--       ScoreNull (admissionScore Defd) coef (fun i => word (letter i)) ∧ ∀ i, coef i ≠ 0
--   ```
--
--   Module context and limits: The supplied one-context model has admission-only score and three pairwise distinct word classes with invisible combination A+B-C. No declared form is verified for this example, and its score is not asserted physical. The sure test is equivalent to the empty word only for trivial values.
--
--   Source scope parameters:
--
--   ```lean
--   universe uV
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_split_world:262; pullbacks v39; source SHA-256 ab8c5d883c4869eacb9234c07f3222c655df1746ff6238076e60f1ea564a8e57']

import Definitions.hex_eb.hex_95.Def_APFPaper5_K2_split_world_Vocabulary
import Definitions.hex_e1.hex_94.Def_APFPaper5_K2_ClosedBoundary
import Definitions.hex_4c.hex_f2.Def_APFPaper5_K2_closed_boundary_on_words_Vocabulary
import Theorems.hex_1f.hex_89.Thm_APFPaper5_K2_readoutEq_append
import Theorems.hex_6a.hex_80.Thm_APFPaper5_K2_mulClass_assoc
import Theorems.hex_80.hex_bb.Thm_APFPaper5_K2_oneClass_mul
import Theorems.hex_b3.hex_f8.Thm_APFPaper5_K2_mul_oneClass
import Theorems.hex_24.hex_89.Thm_APFPaper5_K2_neverDefined_sandwich
import Theorems.hex_62.hex_a2.Thm_APFPaper5_K2_readoutEq_of_neverDefined
import Theorems.hex_75.hex_75.Thm_APFPaper5_K2_never_class_mul
import Theorems.hex_a4.hex_45.Thm_APFPaper5_K2_mul_never_class
import Theorems.hex_b3.hex_40.Thm_APFPaper5_K2_toldApart_of_not_readoutEq
import Theorems.hex_c4.hex_6c.Thm_APFPaper5_K2_not_readoutEq_of_toldApart
import Theorems.hex_46.hex_7e.Thm_APFPaper5_K2_not_readoutEq_iff_toldApart
import Theorems.hex_d0.hex_1b.Thm_APFPaper5_K2_toldApart_one_is_defined
import Theorems.hex_25.hex_71.Thm_APFPaper5_K2_told_apart_by_admitted_word
import Theorems.hex_6f.hex_81.Thm_APFPaper5_K2_scoreNull_sandwich
import Theorems.hex_90.hex_a8.Thm_APFPaper5_K2_score_eq_of_readoutEq
import Theorems.hex_37.hex_93.Thm_APFPaper5_K2_scoreNull_pair_of_readoutEq
import Theorems.hex_7f.hex_cf.Thm_APFPaper5_K2_admissionScore_of_defd
import Theorems.hex_df.hex_d3.Thm_APFPaper5_K2_admissionScore_of_not_defd
import Theorems.hex_66.hex_90.Thm_APFPaper5_K2_admissionScore_zeroConvention
import Theorems.hex_fe.hex_c4.Thm_APFPaper5_K2_admissionScore_eq_one_iff
import Theorems.hex_fa.hex_a6.Thm_APFPaper5_K2_readoutEq_iff_admissionScore_eq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.K2.SplitWorld
end APFPaper5.K2.SplitWorld
open APFPaper5
open APFPaper5.K2
open APFPaper5.K2.SplitWorld
universe uV




































/-! ### The three words are told apart -/







/-! ### Yes plus no is the sure test, for every admission score -/

theorem APFPaper5.K2.SplitWorld.points_apart_and_a_combination_no_score_sees {Val : Type uV}
    (value : (g : Unit) → WordFrom Frag g → Raw g → Val) :
    (¬ ReadoutEq Defd value (word Letter.A) (word Letter.B) ∧
      ¬ ReadoutEq Defd value (word Letter.A) (word Letter.Cc) ∧
      ¬ ReadoutEq Defd value (word Letter.B) (word Letter.Cc)) ∧
    ScoreNull (admissionScore Defd) coef (fun i => word (letter i)) ∧ ∀ i, coef i ≠ 0 := by sorry
