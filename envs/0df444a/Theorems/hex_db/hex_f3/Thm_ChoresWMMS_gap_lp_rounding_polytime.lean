-- Prove2me | Theorems.hex_db.hex_f3.Thm_ChoresWMMS_gap_lp_rounding_polytime
-- name    : ChoresWMMS.gap_lp_rounding_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:10:21.000522+00:00
-- url     : https://prove2.me/theorems/dbf30aab-5266-5a3b-a6ae-df363558d193
-- title:
--   Polytime GAP rounding: feasible LP with thresholds $T_i$ $\Rightarrow$ allocation with $v_i(A_i)\le2T_i$ ([29], App. A.2)
-- statement:
--   This is the rounding step of Theorem 2's algorithm (Appendix A.2): the Shmoys–Tardos rounding for the generalized assignment problem [29], made polynomial-time, in the encoding of `ChoresWMMS_Complexity`.
--
--   There is a function $R$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, with the following property. Let $I$ be a valid rational instance (positive weights, nonnegative costs) with agents $1,\dots,n$ and items $e_1,\dots,e_m$, and let $T_1,\dots,T_n$ be rational thresholds. Suppose the linear program
--   $$
--   \begin{aligned}
--   &x_{ij}\ge0, \qquad \sum_{i=1}^{n}x_{ij}=1\ \ (j\in[m]),\\
--   &x_{ij}>0\ \Rightarrow\ v_i(e_j)\le T_i, \qquad \sum_{j=1}^{m}v_i(e_j)\,x_{ij}\le T_i\ \ (i\in[n])
--   \end{aligned}
--   $$
--   has a real solution. Then $R(\langle I\rangle\langle T_1\rangle\cdots\langle T_n\rangle)$ is the code of an allocation $A=(A_1,\dots,A_n)$ with
--   $$
--   v_i(A_i)\ \le\ 2\,T_i\qquad(i=1,\dots,n).
--   $$
--
--   The algorithm computes a basic feasible solution of the program and rounds it with the bipartite-matching technique of Shmoys and Tardos. Each agent then exceeds its threshold by at most one item, and that item costs at most $T_i$. With $T_i\approx\alpha\,\mathrm{WMMS}_i$ this turns a fractional $\alpha$-WMMS allocation into an integral $2\alpha$-WMMS allocation.
--
--   **Formalization Note** The output is `allocationCode A`, the owner of each item in item order. Polynomial time is `CookPvsNP.PolyTimeComputable` on `List Bool`.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30), rounding step citing [29] Shmoys & Tardos, 'An approximation algorithm for the generalized assignment problem', Math. Program. 62:461-474, 1993.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem gap_lp_rounding_polytime :
    ∃ R : List Bool → List Bool, CookPvsNP.PolyTimeComputable R ∧
      ∀ (I : RatInstance) (T : Fin (I.nPred + 1) → ℚ), I.toInstance.Valid →
        (∃ x : Fin (I.nPred + 1) → Fin I.m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
          (∀ i j, 0 < x i j → (I.v i j : ℝ) ≤ T i) ∧
          (∀ i, ∑ j, (I.v i j : ℝ) * x i j ≤ T i)) →
        ∃ A : Fin I.m → Fin (I.nPred + 1),
          R (I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i))) =
            allocationCode A ∧
          ∀ i, I.toInstance.cost i (bundle A i) ≤ 2 * T i := by sorry

end ChoresWMMS
