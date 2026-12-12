-- Prove2me | Theorems.hex_f5.hex_53.Thm_RandAKR_theorem_1
-- name    : RandAKR.theorem_1
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:22:47.787224+00:00
-- url     : https://prove2.me/theorems/f5537686-73a8-5f9b-b36d-f24976554dfb
-- title:
--   Theorem 1 — $R_{1/3}(f)=\Omega(n^{3/2})$ for monotone graph properties
-- statement:
--   Let $f$ be a property of undirected simple graphs on $n$ vertices: a $\{0,1\}$-valued function of graphs that is invariant under relabelling the vertices. Call $f$ *monotone* if adding edges never changes its value from $1$ to $0$, or never from $0$ to $1$, and *nontrivial* if it takes both values. Let $R_{1/3}(f)$ be the least worst-case number of adjacency queries made by a randomized algorithm that errs with probability at most $1/3$ on every graph.
--
--   There is an absolute constant $c>0$ such that for every $n$ and every nontrivial monotone graph property $f$ on $n$ vertices,
--   $$R_{1/3}(f)\ \ge\ c\,n^{3/2}.$$
--
--   This improves the exponent $4/3$ of Hajnal's bound. The randomized Aanderaa–Karp–Rosenberg conjecture asserts $R_{1/3}(f)=\Omega(n^2)$.
--
--   **Formalization Note** The paper assumes without loss of generality that monotone properties are increasing; the formal statement covers increasing and decreasing properties. For $n\le1$ there is no nontrivial property. The constant is uniform over all $n$, which is equivalent to the asymptotic form because $R_{1/3}(f)\ge1$ for every nontrivial $f$.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 2, Theorem 1

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem theorem_1 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : SimpleGraph (Fin n) → Bool),
      IsGraphProperty f → (Monotone f ∨ Antitone f) → IsNontrivial f →
        c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ graphR f := by sorry
end RandAKR
