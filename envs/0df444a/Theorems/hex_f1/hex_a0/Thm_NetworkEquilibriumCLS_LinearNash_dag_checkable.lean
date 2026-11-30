-- Prove2me | Theorems.hex_f1.hex_a0.Thm_NetworkEquilibriumCLS_LinearNash_dag_checkable
-- name    : NetworkEquilibriumCLS.LinearNash.dag_checkable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:44:05.482544+00:00
-- url     : https://prove2.me/theorems/f1a0c2fc-c159-463b-869c-0e2fd1d2d29d
-- title:
--   Polynomial-time verification of exact DAG congestion equilibria
-- statement:
--   For every exponent $k\in\mathbb N$, the checking relation of the length-bounded acyclic network congestion problem is decidable in polynomial time:
--
--   $$L_k=\{\,x\#y:\ x \text{ encodes a valid acyclic linear network game without parallel edges, } y \text{ encodes an exact Nash equilibrium of it, } |y|\le(|x|+1)^k+k\,\}\in\mathrm P.$$
--
--   An answer lists, for each player, simple source–sink paths (as edge-index lists) with nonnegative rational probabilities summing to one; it is a Nash equilibrium if no player can lower its expected cost by switching to any simple path, the expectation being over independent choices of the players.
--
--   This is the verification clause of TFNP membership for the acyclic problem in Theorem 5.1. Although players have exponentially many paths, the check is polynomial: a player's expected cost on a path $P'$ is $\sum_{e\in P'}\alpha_e\,(1+\sum_{j\ne i}\Pr[e\in P_j])$, so the best deviation is a shortest path with nonnegative weights.
--
--   **Formalization Note** The language is over the alphabet `Option (Bool ⊕ Bool)` with separator `none` (Cook's checking-relation language), and $\mathrm P$ uses Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Theorem 5.1 (p.14), membership: the problem is in TFNP (polynomially checkable answers, Section 1.1 output format)

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem dag_checkable (k : ℕ) :
    CookPvsNP.checkLang (fun x y => (bounded dagSearch k).valid x ∧ (bounded dagSearch k).answer x y) ∈
      CookPvsNP.P (Option (Bool ⊕ Bool)) := by sorry

end NetworkEquilibriumCLS.LinearNash
