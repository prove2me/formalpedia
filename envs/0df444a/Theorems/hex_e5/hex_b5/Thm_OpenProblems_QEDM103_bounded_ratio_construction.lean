-- Prove2me | Theorems.hex_e5.hex_b5.Thm_OpenProblems_QEDM103_bounded_ratio_construction
-- name    : OpenProblems.QEDM103.bounded_ratio_construction
-- status  : Open
-- author  : @furkandotpy
-- created : 2026-11-28T16:23:49.353345+00:00
-- url     : https://prove2.me/theorems/e5b50c1d-ab12-58ae-adcb-f9fb82c3f878
-- title:
--   Dense $C_8$-free graphs at orders in every interval $[M, KM]$
-- statement:
--   For a graph $G$ write $e(G)$ for its number of edges, and call $G$ **$C_8$-free** if it contains no cycle of length $8$ as a subgraph (not necessarily induced).
--
--   There exist a constant $c>0$, an integer $K\ge 1$ and a threshold $M_0$ such that for every $M\ge M_0$ some order $m$ in the interval $[M,KM]$ carries a dense $C_8$-free graph:
--
--   $$
--   \forall\, M\ge M_0\quad \exists\, m\in[M,KM]\quad \exists\, G \text{ on } m \text{ vertices}:\qquad G \text{ is } C_8\text{-free} \quad\text{and}\quad e(G)\ge c\,m^{5/4}.
--   $$
--
--   In terms of the Turán number, $\mathrm{ex}(m,C_8)\ge c\,m^{5/4}$ holds along a set of orders $m$ whose consecutive members differ by at most a bounded factor.
--
--   This is a relaxation of the QED-M103 claim (`OpenProblems.QEDM103.claim`), which asks for such a graph at **every** large order $n$. It matches how algebraic constructions arrive: they produce graphs only at special orders, for instance orders determined by a prime power $q$. Because adding isolated vertices preserves $C_8$-freeness and the edge count, $\mathrm{ex}(n,C_8)$ is nondecreasing in $n$, so this statement implies the claim with constant $c\,(2K)^{-5/4}$; conversely, the claim implies it with $K=1$. The two statements are therefore equivalent. A construction that works only for infinitely many orders with unbounded ratio gaps would not suffice.
--
--   **Formalization Note** Graphs are `SimpleGraph (Fin m)`. $C_8$-freeness is `¬ HasC8 G` from the definition `QED_M103` (no injective cyclic sequence of $8$ vertices with consecutive ones adjacent), the edge count is `G.edgeSet.ncard`, and $m^{5/4}$ is the real power `(m : ℝ) ^ ((5 : ℝ) / 4)`, exactly as in `OpenProblems.QEDM103.Claim`. The ratio bound $K$ is a natural number.
-- source:
--   QED open problem QED-M103, https://floration.github.io/QED/#QED-M103. Bounded-ratio relaxation of OpenProblems.QEDM103.Claim, following the formalization notes of the definition QED_M103: monotonicity of ex(n, C_8) transfers a lower bound across bounded-ratio gaps between orders.

import Mathlib
import Definitions.hex_19.hex_fa.Def_QED_M103

namespace OpenProblems.QEDM103
theorem bounded_ratio_construction :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ m : ℕ, M ≤ m ∧ m ≤ K * M ∧
        ∃ G : SimpleGraph (Fin m), ¬ HasC8 G ∧
          c * (m : ℝ) ^ ((5 : ℝ) / 4) ≤ (G.edgeSet.ncard : ℝ) := by sorry
end OpenProblems.QEDM103
