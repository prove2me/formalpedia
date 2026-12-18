-- Prove2me | Theorems.hex_f8.hex_15.Thm_P07_ControlFormulaSelectionBound
-- name    : P07_ControlFormulaSelectionBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T08:21:05.33124+00:00
-- url     : https://prove2.me/theorems/f81574de-7416-51b5-9aff-152ac71552d3
-- title:
--   Semantics and size of formula expansion over arbitrary Boolean tests
-- statement:
--   For any list of k Boolean test formulas and any family of leaf formulas, the complete tree of negation/implication multiplexers evaluates to the leaf indexed by the actual test values (in the stated reverse-accumulator convention). Tests may be correlated or repeated. If every leaf has size at most A and every test has size at most B, the tree size plus 2B+6 is at most 2^k(A+2B+6). The empty test list is included. This is an elementary control-expansion component; it is not a complete Frege-simulation theorem or a lower bound.
-- source:
--   P07 control-expansion component. Standard multiplexer expansion; no claim of mathematical originality.

import Definitions.hex_6d.hex_10.Def_P07_ControlExpansion

theorem P07_ControlFormulaSelectionBound :
    (∀ (leaf : List Bool → ControlExpansion.F) (v : ℕ → Bool)
       (ts : List ControlExpansion.F) (acc : List Bool),
       ControlExpansion.value v (ControlExpansion.render leaf ts acc) =
         ControlExpansion.value v (leaf ((ts.map (ControlExpansion.value v)).reverse ++ acc))) ∧
    (∀ (leaf : List Bool → ControlExpansion.F) (ts : List ControlExpansion.F)
       (acc : List Bool) (A B : ℕ),
       (∀ w, ControlExpansion.size (leaf w) ≤ A) →
       (∀ t ∈ ts, ControlExpansion.size t ≤ B) →
       ControlExpansion.size (ControlExpansion.render leaf ts acc) + (2 * B + 6) ≤
         2 ^ ts.length * (A + (2 * B + 6))) := by sorry
