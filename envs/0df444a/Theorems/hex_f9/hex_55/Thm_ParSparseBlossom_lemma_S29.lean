-- Prove2me | Theorems.hex_f9.hex_55.Thm_ParSparseBlossom_lemma_S29
-- name    : ParSparseBlossom.lemma_S29
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:40.128489+00:00
-- url     : https://prove2.me/theorems/f9552805-5d3b-536c-86b1-16fd1eaf6f2b
-- title:
--   Lemma S29 — $P(N_{k,i})$ is a $(d^E_k+w_{\max},b^E_k-w_{\max})_V$-cluster in $\hat D_k$
-- statement:
--   Let $G$ be a finite graph with positive weights, $D\subseteq V$, $N\subseteq E$, and let $N_{k,i}$ be a level-$k$ error cluster, i.e. a nonempty $(d^E_k,b^E_k)_E$-cluster in $N_k$. With $\hat D_k=(D\cup V_{bd})\cap\bigcup_{e\in N_k}\partial e$, the associated processing cluster $P(N_{k,i})=(D\cup V_{bd})\cap\bigcup_{e\in N_{k,i}}\partial e$ is a $(d^E_k+w_{\max},b^E_k-w_{\max})_V$-cluster in $\hat D_k$.
--
--   Differences from the source:
--   - generalization: D the detection events of the faulty-edge set → any vertex set D; reason: the proof uses only the definitions of P and D̂_k; the detection events are an instance
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S29, p. 32

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S29 (arXiv:2609.12262v1, p. 32), conversion between edge clusters and vertex clusters:
let `N_{k,i}` be a level-`k` error cluster (a `(d^E_k, b^E_k)_E`-cluster in `N_k`) and
`D̂_k = (D ∪ V_bd) ∩ ⋃_{e ∈ N_k} ∂e`. Then `P(N_{k,i}) = (D ∪ V_bd) ∩ ⋃_{e ∈ N_{k,i}} ∂e` is a
`(d^E_k + w_max, b^E_k - w_max)_V`-cluster in `D̂_k`. -/
theorem lemma_S29 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dE bE : ℕ → ℝ) (D : Set V) (N : Set W.G.edgeSet) (k : ℕ) (C : Set W.G.edgeSet)
    (hC : W.IsErrCluster dE bE N k C) :
    W.VIsCluster (W.hatD dE bE D N k) (dE k + W.wmax) (bE k - W.wmax) (W.assocP D C) := by sorry

end ParSparseBlossom
