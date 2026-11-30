-- Prove2me | Theorems.hex_db.hex_f1.Thm_RhoMin_lower_bound
-- name    : RhoMin.lower_bound
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:46:08.698172+00:00
-- url     : https://prove2.me/theorems/dbf1a7c9-67c8-4636-9127-4fd32b2695f9
-- title:
--   Lower bound: $n + 1 \le 2^{\rho(\sigma)}$
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   For every $n \ge 1$ and every permutation $\sigma$ of $[n]$,
--
--   $$
--   n + 1 \le 2^{\rho(\sigma)} .
--   $$
--
--   Equivalently $\rho(\sigma) \ge \lceil \log_2(n+1) \rceil$ for every $\sigma$, which is the lower half of the main theorem.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 2, Theorem 1.2(a)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Inv
open RhoMin

theorem RhoMin.lower_bound {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : n + 1 ≤ 2 ^ rho σ := by sorry
