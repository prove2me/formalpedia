-- Prove2me | Theorems.hex_e5.hex_38.Thm_SignFreeOracle_Separation_Diag_yes_maxDegree
-- name    : SignFreeOracle.Separation.Diag.yes_maxDegree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:19.93731+00:00
-- url     : https://prove2.me/theorems/e5380f92-86ee-496b-b39d-7ffb8a2186e9
-- title:
--   Maximum degree of the YES graph
-- statement:
--   For every sufficiently large admissible $n$ and every base graph $B$ satisfying the conditions of Lemma 3.5, the YES graph $G_n$ of Definition 3.7 has maximum degree at most $2n-\sqrt n$.
--
--   Every base vertex has $n$ base neighbours and $(\sqrt n-1)\sqrt n$ attached tree roots, every internal tree vertex has degree $d_{n,1}=2n-\sqrt n$, tree leaves have degree $1$ and padding vertices are isolated (source, discussion after Definition 3.8).
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 3.2, Definition 3.8 and Lemma 3.9 (degree count of the YES graph)

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open SignFreeOracle.Separation

theorem yes_maxDegree : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
      maxDegree (yesGraph n NB B) ≤ 2 * n - Nat.sqrt n := by sorry

end SignFreeOracle.Separation.Diag
