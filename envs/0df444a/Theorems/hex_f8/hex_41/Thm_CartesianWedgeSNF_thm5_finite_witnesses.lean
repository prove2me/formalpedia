-- Prove2me | Theorems.hex_f8.hex_41.Thm_CartesianWedgeSNF_thm5_finite_witnesses
-- name    : CartesianWedgeSNF.thm5_finite_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:21:15.148867+00:00
-- url     : https://prove2.me/theorems/f84160bb-9195-589d-b4bd-278382b59635
-- title:
--   Thm5 finite witnesses: Theorem 5: Concrete exact finite witness certificates (0 axioms, pure decide)
-- statement:
--   Theorem 5: Concrete exact finite witness certificates (0 axioms, pure decide).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianWedgeSNF.thm5_finite_witnesses` from `src/lean/CartesianWedgeSNFCore.lean` (`ARR-2026-0VV665Y7NH9J9VK6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Wedge-Sum Unimodular Congruence, Arrowhead Smith Normal Form, and Exact Pseudodeterminant Laws of Arbitrary d-Fold Cartesian Products G_1 [] G_2 [] ..", AIRR.SCIENCE record ARR-2026-0VV665Y7NH9J9VK6, https://airr.science/papers/ARR-2026-0VV665Y7NH9J9VK6/ â€” src/lean/CartesianWedgeSNFCore.lean#L161-L174

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem CartesianWedgeSNF.thm5_finite_witnesses :
    gramProdAux 12 [3, 4] = 432 ∧
    gramProdAux 15 [3, 5] = 2025 ∧
    gramProdAux 8 [2, 2, 2] = 64 ∧
    gramProdAux 18 [2, 3, 3] = 11664 ∧
    gramProdAux 27 [3, 3, 3] = 531441 ∧
    gramProdAux 12 [3, 4] * 17 = 7344 ∧
    gramProdAux 15 [3, 5] * 28 = 56700 ∧
    gramProdAux 8 [2, 2, 2] * 12 = 768 ∧
    gramProdAux 27 [3, 3, 3] * 54 = 28697814 ∧
    (3 * 2 ^ (3 * 3 - 1) = 768) ∧
    (4 * 2 ^ (4 * 4 - 1) = 131072) := by sorry
