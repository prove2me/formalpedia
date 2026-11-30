-- Prove2me | Theorems.hex_f0.hex_78.Thm_APFPaper5_K1_CheapBook_cheap_faithful
-- name    : APFPaper5.K1.CheapBook.cheap_faithful
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T23:49:21.736561+00:00
-- url     : https://prove2.me/theorems/f0789b04-2cb4-42bc-b2df-6e1c167bffe9
-- title:
--   Cheap shared-record book: the cheap shared book has a faithful nonnegative form
-- statement:
--   In the cheap shared-record book, the shared-cost table of the supplied three-distinction cheap book satisfies FaithfulNonnegDiagonal under identity exchange.
--
--   Publication scope: These are finite table-form claims with identity role exchange. They do not construct the physical ordered score, its alternating part, a general boundary-role isomorphism, K3 profile binding, K2-K6, or Born. These are record books, not worlds of all eight forms. The cheap book does not have each index novel over all the others, so it is not a counterexample to the counted-family bridge or its bound. Formal label count is not support-independent capacity count.
-- source:
--   ['C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/source/Theorems/Thm_APFPaper5_K1_shared_record_books.lean:180 (source SHA256 5f2cb8a13ff5f70388d8fcbe769e915f32b0045b3cbc71e484dc68159d75b9d4; APFPaper5.K1.CheapBook.cheap_faithful)', 'C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/reviews/rv2_v66_v22_review.json (SHA256 365ce42aeeada41fa76b7443fe2b5af6017c7fdeb2bb28169266b6dbba622948; modules[Theorems.Thm_APFPaper5_K1_shared_record_books].declarations[APFPaper5.K1.CheapBook.cheap_faithful])']

import Definitions.hex_1f.hex_47.Def_APFPaper5_K1_shared_record_books_Vocabulary
import Definitions.hex_29.hex_2b.Def_APFPaper5_K1_table_kernel_and_support_Vocabulary
import Theorems.hex_29.hex_77.Thm_APFPaper5_K1_atomTable_form_eq_zero_iff
import Theorems.hex_7d.hex_e8.Thm_APFPaper5_K1_atomTable_faithful_iff
import Theorems.hex_24.hex_85.Thm_APFPaper5_K1_atomTable_row_eq_of_same_marks
import Theorems.hex_c8.hex_62.Thm_APFPaper5_K1_atomTable_merge_of_same_marks
import Theorems.hex_fd.hex_86.Thm_APFPaper5_K1_atomTable_eq_zero_of_disjoint
import Theorems.hex_0e.hex_30.Thm_APFPaper5_K1_card_mul_le_sum_of_private
import Theorems.hex_74.hex_a7.Thm_APFPaper1_Source_sum_needed_le_bill
import Theorems.hex_68.hex_f9.Thm_APFPaper1_Source_familyCost_eq_sum_of_available
import Theorems.hex_84.hex_2c.Thm_APFPaper1_Source_supportNovel_of_private_record
import Theorems.hex_b7.hex_be.Thm_APFPaper1_Source_supportNovel_of_private_record_count
import Theorems.hex_36.hex_17.Thm_APFPaper1_Source_marginal_ge_of_private_record
import Theorems.hex_29.hex_c0.Thm_APFPaper1_Source_each_private_excludes_riding
import Theorems.hex_e2.hex_a7.Thm_APFPaper1_Source_supportNovel_of_each_private
import Theorems.hex_0d.hex_80.Thm_APFPaper1_Source_marginal_zero_of_no_own_record
import Theorems.hex_a3.hex_29.Thm_APFPaper1_Source_needs_own_record_of_supportNovel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source
namespace APFPaper5.K1
end APFPaper5.K1
open APFPaper5.K1
universe u v



/-! ### The coarse book: n distinctions, one record -/

namespace CoarseBook
end CoarseBook
open CoarseBook
/-! ### The cheap-shared book: three distinctions, no private record, a faithful form -/

namespace CheapBook
end CheapBook
open CheapBook

theorem APFPaper5.K1.CheapBook.cheap_faithful :
    FaithfulNonnegDiagonal
        (tableForm (fun i j : Fin 3 => sharedCost (recordModelCost w fam) {i} {j}))
        (LinearEquiv.refl ℝ (Fin 3 → ℝ)) := by sorry
