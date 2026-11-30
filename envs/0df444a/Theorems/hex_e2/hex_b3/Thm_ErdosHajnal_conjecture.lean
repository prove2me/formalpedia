-- Prove2me | Theorems.hex_e2.hex_b3.Thm_ErdosHajnal_conjecture
-- name    : ErdosHajnal.conjecture
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T21:11:00.815033+00:00
-- url     : https://prove2.me/theorems/e2b3f747-8f1a-51b9-941d-bad8afb5f2e6
-- title:
--   The Erdős–Hajnal conjecture
-- statement:
--   For every finite graph $H$ there exists a constant $c>0$ such that every finite graph $G$ with no induced subgraph isomorphic to $H$ has a clique or an independent set of size at least $|G|^{c}$. Equivalently, $\kappa(G)\ge |G|^{c}$, where $\kappa(G)=\max(\omega(G),\alpha(G))$. This is Erdős Problem 61, the Erdős–Hajnal conjecture. The exponent depends only on $H$ and is not fixed numerically.
-- source:
--   Erdős Problem 61, https://www.erdosproblems.com/61. P. Erdős and A. Hajnal, Ramsey-type theorems, Discrete Appl. Math. 25 (1989), 37–52, https://doi.org/10.1016/0166-218X(89)90045-0. The problem asks: for every graph $H$, is there $c=c(H)>0$ such that every graph on $n$ vertices with no induced copy of $H$ contains a complete subgraph or an independent set on at least $n^c$ vertices?

import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem conjecture {W : Type} [Fintype W] (H : SimpleGraph W) :
    ErdosHajnalConjectureFor H := by
  sorry

end ErdosHajnal
