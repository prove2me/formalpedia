-- Prove2me | Theorems.hex_de.hex_09.Thm_MOLS_existence_except_two_six
-- name    : MOLS.existence_except_two_six
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T08:25:23.919367+00:00
-- url     : https://prove2.me/theorems/de09b898-41c3-555d-af03-570adc53476d
-- title:
--   Two orthogonal Latin squares exist at every order except two and six
-- statement:
--   Let n be a natural number other than 2 and 6. Then there exist two orthogonal Latin squares of order n. At n=0 this uses the formal convention for empty squares, and order 1 is trivial. For the remaining orders the proof uses the direct-product construction, truncated transversal designs, and finite designs checked in Lean. This is the existence direction of the Bose–Shrikhande–Parker classification. Alexander Richard Towell directed the formalization with substantial OpenAI Codex assistance.
-- source:
--   R. C. Bose, S. S. Shrikhande, and E. T. Parker, “Further Results on the Construction of Mutually Orthogonal Latin Squares and the Falsity of Euler’s Conjecture,” Canadian Journal of Mathematics, vol. 12, pp. 189–203, 1960. doi:10.4153/CJM-1960-016-5 Theorem 10, pp. 202–203, existence direction. The finite design sources include Theorems 3 and 9, Examples (2), (11) and (12).

import Mathlib
import Definitions.hex_f7.hex_0d.Def_MOLS

theorem MOLS.existence_except_two_six {n : ℕ} (h : n ≠ 2 ∧ n ≠ 6) : Nonempty (MOLS n) := by sorry
