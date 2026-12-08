-- Prove2me | Theorems.hex_ee.hex_48.Thm_Prove2MeCyrusianKaplanOrdinarization_exact_quasipolynomial
-- name    : Prove2MeCyrusianKaplanOrdinarization.exact_quasipolynomial
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:21:12.103584+00:00
-- url     : https://prove2.me/theorems/ee489643-847d-5371-9467-5707d86558fe
-- title:
--   The count at every positive genus and the degree in every residue
-- statement:
--   For every positive r there is a positive period p and a rational polynomial of exact degree 2r for each residue modulo p. At every positive genus g the polynomial for its residue, evaluated at g, equals the exact count. [Original source](https://arxiv.org/html/2506.10222) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cyrusian-kaplan-ordinarization/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cyrusian-kaplan-ordinarization/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/cyrusian-kaplan-ordinarization/FORMALIZATION.md)
-- source:
--   Cyrusian and Kaplan, Ordinarization numbers of numerical semigroups, Proposition 1.4, Theorem 3.4 and Remark 3.7, https://arxiv.org/html/2506.10222

import Definitions.hex_32.hex_8c.Def_Prove2MeCyrusianKaplanOrdinarization

open Prove2MeCyrusianKaplanOrdinarization

open scoped BigOperators

theorem Prove2MeCyrusianKaplanOrdinarization.exact_quasipolynomial (r : ℕ) (_hr : 0 < r) :
    ∃ (period : ℕ) (_hperiod : 0 < period) (poly : ℕ → Polynomial ℚ),
      (∀ j < period, (poly j).natDegree = 2*r) ∧
      ∀ g : ℕ, 0 < g → (poly (g%period)).eval (g : ℚ) = (count g r : ℚ) := by sorry
