-- Prove2me | Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
-- name    : PerishableInventory.packing_recursion
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T01:29:18.53983+00:00
-- url     : https://prove2.me/theorems/eb25e869-0044-44f6-b0f1-05c43f5f30b1
-- title:
--   Eq. (2): a one-pass recursion for the window packing, and its shape in the requests
-- statement:
--   Fix a shelf life $m\ge1$, a demand sequence $d_0,d_1,\dots$ and requests $y_0,y_1,\dots$. As in eq. (1), the lifetime window that starts in period $i$ covers periods $i,\dots,i+m-1$ and has surplus $y_i-Z_i$ with $Z_i=d_i+\cdots+d_{i+m-1}$, and $P_n(y)$ is the largest total surplus of disjoint complete windows in periods $0,\dots,n-1$, the empty collection included.
--
--   1. **Recursion (eq. (2)).** $P_0(y)=\cdots=P_{m-1}(y)=0$, and for $n\ge m$, with $i=n-m$ the start of the window that ends in period $n-1$,
--   $$P_n(y)=\max\{P_{n-1}(y),\,P_i(y)+y_i-Z_i\}.$$
--   A maximizing collection either omits the window that ends in the last period, or includes it and uses earlier windows only before its start. One pass through the requests and demands therefore computes all values through period $n$.
--   2. **Shape.** For each $n$, $P_n(y)$ is convex and nondecreasing in the requests $y$, because each collection's total surplus is affine in $y$ with nonnegative coefficients.
--
--   **Formalization Note** Periods are indexed from $0$, so period $t$ here is period $t+1$ of the paper; the paper's $P_{i-1}(y)+y_i-Z_i$ with $i=n-m+1$ becomes $P_{n-m}(y)+y_{n-m}-Z_{n-m}$. The statement holds for all real demands and requests. Convexity and monotonicity refer to $P_n$ as a function on the space of request sequences $\mathbb N\to\mathbb R$ with the pointwise order. `packing` and `windowSurplus` are defined in `perishable_inventory_dynamics`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3.1, eq. (2) and the paragraph that follows it, p. 8; Online Appendix A.2, p. ec3.

import Mathlib
import Definitions.hex_90.hex_e1.Def_perishable_inventory_dynamics

namespace PerishableInventory

theorem packing_recursion (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) :
    (∀ (y : ℕ → ℝ) (n : ℕ), n < m → packing m n d y = 0) ∧
      (∀ (y : ℕ → ℝ) (n : ℕ), m ≤ n →
        packing m n d y =
          max (packing m (n - 1) d y) (packing m (n - m) d y + windowSurplus m d y (n - m))) ∧
      ∀ n : ℕ, ConvexOn ℝ Set.univ (fun y : ℕ → ℝ => packing m n d y) ∧
        Monotone (fun y : ℕ → ℝ => packing m n d y) := by sorry

end PerishableInventory
