-- Prove2me | Theorems.hex_ec.hex_e7.Thm_ErdosHajnal_prime_six_leaffree_classification
-- name    : ErdosHajnal.prime_six_leaffree_classification
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-05T01:48:36.06139+00:00
-- url     : https://prove2.me/theorems/ece7661b-39c9-5932-81da-8300d33d7c7b
-- title:
--   Classification of the six-vertex leaf-free prime graphs
-- statement:
--   **Classification of the prime graphs on six vertices with no vertex of degree one in the graph or its complement.**
--
--   Let $G$ be a finite simple graph on exactly six vertices that is *prime*: every module of $G$ is empty, all of $V(G)$, or a singleton. Suppose that neither $G$ nor its complement has a vertex of degree one. Then $G$ is isomorphic to one of the six graphs listed in the definition `ErdosHajnal_SixGraphs`: the $6$-cycle, the $6$-cycle with a chord between two opposite vertices, the $5$-cycle with a vertex adjacent to two adjacent vertices, the triangular prism, and the two $8$-edge complements of the two $7$-edge graphs.
--
--   This is a finite statement: it is an enumeration of the $2^{15}$ labelled graphs on six vertices, and it is the classification step in the reduction of the six-vertex leaf-free case of the prime Erdős–Hajnal problem to the six single-graph Erdős–Hajnal statements.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph G` is primeness, `sixGraph i` is the `i`-th of the six graphs on `Fin 6`, and `G ≃g sixGraph i` is a graph isomorphism. The hypotheses `hl` and `hlc` say that $G$ and $G^{\mathsf c}$ have no vertex of degree one.
-- source:
--   Elementary enumeration of the $2^{15}$ labelled graphs on six vertices; the six graphs are the finite remainder of the substitution reduction of N. Alon, J. Pach, J. Solymosi, Combinatorica 21 (2001), 155-170, and the leaf reduction of T. Nguyen, A. Scott, P. Seymour, arXiv:2307.06455, Theorem 1.7.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_f6.hex_41.Def_ErdosHajnal_SixGraphs

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime_six_leaffree_classification {V : Type} [Fintype V] (G : SimpleGraph V)
    (h6 : Fintype.card V = 6) (h : IsPrimeGraph G)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ∃ i : Fin 6, Nonempty (G ≃g sixGraph i) := by
  sorry

end ErdosHajnal
