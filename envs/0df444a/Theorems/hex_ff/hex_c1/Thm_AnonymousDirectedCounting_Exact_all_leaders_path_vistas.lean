-- Prove2me | Theorems.hex_ff.hex_c1.Thm_AnonymousDirectedCounting_Exact_all_leaders_path_vistas
-- name    : AnonymousDirectedCounting.Exact.all_leaders_path_vistas
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:14.021068+00:00
-- url     : https://prove2.me/theorems/ffc1e08c-0595-5b44-ad46-1fb2c8d4ad14
-- title:
--   Lower bound for $n=\ell$: two all-leader paths
-- statement:
--   This is the lower-bound construction of Appendix D for the case $n=\ell$.
--
--   For every $n\ge1$ there are admissible dynamic networks $G$ on $n$ agents and $G'$ on $n+1$ agents, both with exactly $n$ leaders, and agents $x$ of $G$ and $x'$ of $G'$, such that the round-$t$ vistas (history-tree nodes) of $x$ and $x'$ coincide for every $0\le t\le n-1$.
--
--   In the source, $G$ is the static bidirected path $x_0,x_1,\dots,x_{n-1}$ of $n$ leaders, $G'$ is the static bidirected path $x_0,\dots,x_{n-1},y$ with one extra nonleader $y$, and the observed agents are the endpoints $x_0$. Since a deterministic agent's state is a function of its vista and the two networks have different sizes, no algorithm can terminate correctly before round $n$ when $n=\ell$.
--
--   **Formalization Note** The vista of an agent at round $t$ is the value `history G t x : History t`; equal values are exactly isomorphic vistas. For $n=1$ the smaller network is the edgeless singleton, which the cut condition allows.
-- source:
--   Di Luna, Viglietta, STOC 2027 submission #455, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/455.pdf, Appendix D, printed p. 21 (PDF p. 23), 'Case n = ℓ'

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost

set_option autoImplicit false

universe u

namespace AnonymousDirectedCounting.Exact

theorem all_leaders_path_vistas (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : NetworkModel n) (G' : NetworkModel (n + 1)) (x : Fin n) (x' : Fin (n + 1)),
      Admissible G ∧ Admissible G' ∧ G.leaders.card = n ∧ G'.leaders.card = n ∧
      ∀ t : ℕ, t ≤ n - 1 → history G t x = history G' t x' := by sorry

end AnonymousDirectedCounting.Exact
