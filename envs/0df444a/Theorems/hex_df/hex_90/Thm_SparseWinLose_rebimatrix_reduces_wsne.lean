-- Prove2me | Theorems.hex_df.hex_90.Thm_SparseWinLose_rebimatrix_reduces_wsne
-- name    : SparseWinLose.rebimatrix_reduces_wsne
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:27:16.988906+00:00
-- url     : https://prove2.me/theorems/df9081a8-a33c-5b55-939f-7c2fde9a53d1
-- title:
--   ReBimatrix reduces to WSNE of 3-sparse win-lose games
-- statement:
--   This is the chain of eight column simulations in the proof of Theorem 6.
--
--   Fix a positive integer $a$ and let $\varepsilon(m)=\dfrac{1}{a\,m}$. Then there is a constant $c\in\mathbb N$ such that
--   $$
--   \varepsilon\text{-ReBimatrix}(m)\ \le_p\ \text{finding an } N^{-c}\text{-WSNE of a 3-sparse win–lose game},
--   $$
--   where $N$ is the larger number of actions of the produced game.
--
--   Starting from an $m\times m$ game of Definition 5.2, the paper applies a type-one single column simulation to each player (Lemmas 5, 6: a stage 1 game), again (Lemmas 7, 6: a stage 2 game), a dual column simulation (Lemmas 8, 9: a stage 3 game), and a type-two single column simulation (Lemmas 10, 11: a 3-sparse win–lose game). Theorems 3, 4 and 5 show that each simulation maps an $\varepsilon'$-WSNE of the larger game back to an $O(n^2\varepsilon')$-WSNE of the smaller one, so an $O(1/n^{17})$-WSNE of the final game yields an $O(1/n)$-WSNE of the original.
--
--   **Formalization Note** The polynomial-time maps are part of the statement (`CardinalMatching.SearchReduces`); the constant $c$ absorbs both the $O(n^{16})$ blow-up and the factor $a$.
-- source:
--   arXiv:2602.18380v2, proof of Theorem 6, pp. 19-20 (PDF 21-22): eight column simulations (Theorems 3, 4, 5; Lemmas 5-11).

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose
theorem rebimatrix_reduces_wsne (a : ℕ) (ha : 0 < a) :
    ∃ c : ℕ, CardinalMatching.SearchReduces (ReBimatrix (fun m => 1 / ((a : ℝ) * m)))
      (SparseWinLoseWSNE c) := by sorry
end SparseWinLose
