-- Prove2me | Theorems.hex_ec.hex_a3.Thm_NetworkEquilibriumCLS_LinearNash_network_tfnp
-- name    : NetworkEquilibriumCLS.LinearNash.network_tfnp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.167762+00:00
-- url     : https://prove2.me/theorems/eca3f3f6-dfde-4f5d-b1e8-2610e6ac35b3
-- title:
--   Network-Congestion-Nash is a TFNP problem
-- statement:
--   Consider the search problem Network-Congestion-Nash: the input is a finite directed network with unweighted players, each holding a source–target pair joined by at least one path, and homogeneous linear latencies $\ell_e(k)=\alpha_e k$ with rational $\alpha_e\ge 0$; an answer is an exact mixed Nash equilibrium, written as a list of simple paths with rational probabilities for every player. For an exponent $k$, the bounded version admits only answers of length at most $(n+1)^k+k$, where $n$ is the input length.
--
--   There is $k_0$ such that for every $k\ge k_0$ the bounded problem lies in TFNP:
--
--   1. **Totality.** Every valid instance has an answer of length at most $(n+1)^k+k$. By Rosenthal's potential argument the game has a pure Nash equilibrium, and a pure profile is listed in polynomial length.
--   2. **Polynomial answers.** Answer length is bounded by a fixed polynomial in the input length.
--   3. **Efficient verification.** The pair relation can be decided by a polynomial-time Turing machine. Under homogeneous linear latencies, the expected cost to player $i$ of an edge $e$ is $\alpha_e\bigl(1+\sum_{j\ne i}\Pr[e\in P_j]\bigr)$. Hence a profile is an equilibrium exactly when every path in a player's support is a shortest path for these expected edge costs, and this can be checked with one shortest-path computation per player.
--
--   This is the TFNP part of the membership $\mathrm{Network\text{-}Congestion\text{-}Nash}\in\mathrm{CLS}$ that the source invokes after Theorem 5.1.
-- source:
--   Ioannis Anagnostides, Ioannis Panageas, Jingming Yan, STOC 2027 submission #653 (October 2026), p.14 (PDF 15), membership paragraph following Theorem 5.1; Rosenthal, A class of games possessing pure-strategy Nash equilibria, Int. J. Game Theory 2 (1973), Theorem 1 (existence of pure equilibria via the potential)

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem network_tfnp : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → InTFNP (bounded networkSearch k) := by sorry

end NetworkEquilibriumCLS.LinearNash
