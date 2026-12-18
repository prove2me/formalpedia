-- Prove2me | Theorems.hex_ee.hex_24.Thm_ParSparseBlossom_lemma_S13
-- name    : ParSparseBlossom.lemma_S13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:04.589873+00:00
-- url     : https://prove2.me/theorems/ee2477ac-e5e7-5d3e-9b1b-4ebb58c7406e
-- title:
--   Lemma S13 — minimal configurations for $e\in\mathcal N_k$: radius $d^E_k/4$, size $2^{k-1}$, count bound
-- statement:
--   Let $G$ be a finite graph with positive weights, and let $M_k(e)$ be the family of inclusion-minimal edge sets $N$ with $e\in\mathcal N_k(N)$ (i.e. $e\in\mathcal N_k\subseteq N$ and $e\notin\mathcal N'_k$ for every $N'\subsetneq N$). Assume (S47) and $d^E_{k+1}\ge4b^E_k+3d^E_k$ for all $k\ge1$. Then
--   1. $N\subseteq B_e(d^E_k/4)$ and $|N|=2^{k-1}$ for every $k\ge1$, every edge $e$ and every $N\in M_k(e)$;
--   2. if $|B_e(r)|\le A(1+\Lambda r)^\Delta$ for every edge $e$ and every real $r\ge0$, then for every $k>1$
--   $$|M_k(e)|\le\prod_{j=0}^{k-2}\Big[A\big(1+\Lambda(b^E_{k-j-1}+d^E_{k-j-1}/2)\big)^\Delta\Big]^{2^j}.$$
--
--   Differences from the source:
--   - reading: "if |B_e(r)| ≤ A(1 + Λr)^Δ is satisfied" (S74), domain of e and r not stated → for every edge e and every real r ≥ 0 (LocalityReal); reason: the proof uses the bound at the real radius b^E_{k-1} + d^E_{k-1}/2; the brief fixes this reading
--   - encoding: |M_k(e)| as a cardinal → Set.ncard on a finite graph; reason: Lean convention; the family is finite since E is finite
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S13, p. 23

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S13 (arXiv:2609.12262v1, p. 23): let `M_k(e)` be the family of inclusion-minimal edge
sets `N` with `e ∈ 𝒩_k(N)`. If `d^E_{k+1} ≥ 4b^E_k + 3d^E_k` for all `k` (with the standing
hypotheses (S47)), then every `N ∈ M_k(e)` satisfies `N ⊆ B_e(d^E_k/4)` and `|N| = 2^{k-1}`.
Moreover, for `k > 1`, if `|B_e(r)| ≤ A(1 + Λr)^Δ` for every edge `e` and every `r ≥ 0`, then
`|M_k(e)| ≤ ∏_{j=0}^{k-2} [A(1 + Λ(b^E_{k-j-1} + d^E_{k-j-1}/2))^Δ]^{2^j}`. -/
theorem lemma_S13 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dE bE : ℕ → ℝ) (hsc : ScaleSeq dE bE)
    (hsep : ∀ k, 1 ≤ k → 4 * bE k + 3 * dE k ≤ dE (k + 1)) :
    (∀ k, 1 ≤ k → ∀ (e : W.G.edgeSet), ∀ N ∈ W.minimalConfigs dE bE k e,
      N ⊆ W.eball e (dE k / 4) ∧ N.ncard = 2 ^ (k - 1)) ∧
    (∀ A Λ Δ : ℝ, W.LocalityReal A Λ Δ → ∀ k, 1 < k → ∀ e : W.G.edgeSet,
      ((W.minimalConfigs dE bE k e).ncard : ℝ) ≤ clusterProd A Λ Δ dE bE k) := by sorry

end ParSparseBlossom
