-- Prove2me | Theorems.hex_e7.hex_90.Thm_UFThreshold_lemma_S8
-- name    : UFThreshold.lemma_S8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:47.319479+00:00
-- url     : https://prove2.me/theorems/e790e3d2-eef0-572d-8ee3-bd2fcfff3bf4
-- title:
--   Lemma S8 — minimal configurations for $e\in\mathcal N_k$ (corrected: (S39)-(S40) under $d_{k+1}\ge 3d_k+4b_k$)
-- statement:
--   Let $G=(V,E)$ be a graph and let $(d_k)$, $(b_k)$ be monotonically increasing with $b_k\ge d_k>0$ (S30). For an edge $e$ let $M_k(e)$ be the family of inclusion-minimal sets $N\subseteq E$ with $e\in\mathcal N_k(N)$: $e\in\mathcal N_k(N)$, and $e\notin\mathcal N_k(N')$ for every proper subset $N'\subsetneq N$.
--
--   1. If $d_{k+1}\ge 3d_k+4b_k$ for all $k\ge0$ (S38'), then for every $k\ge0$ and every $N\in M_k(e)$: $N\subseteq B_e(d_k/4)$ (S39), and $N$ is finite with $|N|=2^k$ (S40).
--   2. If $d_{k+1}\ge 4d_k+3b_k$ for all $k\ge0$ (S38), and $|B_e(r)|\le\Lambda r^\Delta$ for all edges $e$ and all real $r>0$, with constants $\Lambda,\Delta>0$ (S41), then $M_k(e)$ is finite and
--
--   $$
--   |M_k(e)|\le\prod_{j=0}^{k-1}\Big[\Lambda\Big(b_{k-j-1}+\frac{d_{k-j-1}}2\Big)^{\Delta}\Big]^{2^j}. \tag{S42}
--   $$
--
--   The lemma counts the minimal witnesses of the event $e\in\mathcal N_k$; a union bound over them gives the doubly exponential decay of Lemma 6.
--
--   Differences from the source:
--   - correction: (S39) and (S40) under (S38) d_{k+1} ≥ 4d_k + 3b_k for all k ≥ 0 → (S39) and (S40) under 3 d_k + 4 b_k ≤ d_{k+1} for all k ≥ 0; (S42) keeps the printed (S38); reason: the proof's step (S44) needs B_e(3d_k/4 + b_k) ⊆ B_e(d_{k+1}/4), i.e. d_{k+1} ≥ 3d_k + 4b_k. Counterexample to (S39) under (S38): a long path, d_0 = 1, b_0 = 10, d_1 = 34, N = {e, e'} with dist(e,e') = 10 lies in M_1(e) but not in B_e(8.5); to (S40): edges at path positions 0, 10, 20 form a set in M_2(e) of size 3 (DISPROOF.md §1). (S42) does not use (S39)-(S40) and is kept under (S38). Excluded for (S39)-(S40): sequences with 4d_k + 3b_k ≤ d_{k+1} < 3d_k + 4b_k for some k
--   - reading: 'minimal-size subsets of E implying e ∈ 𝒩_k' → inclusion-minimal sets (condition 2 of the lemma), finiteness asserted in the conclusion; reason: condition 2 of the lemma is inclusion-minimality; members are not assumed finite, finiteness is proved
--   - reading: the lemma's sequences → hypothesis ScaleSeq d b (monotone, b_k ≥ d_k > 0); reason: standing hypotheses (S30) of Definition S5, on which 𝒩_k is defined
--   - encoding: |M_k(e)| → Set.ncard together with the finiteness of M_k(e); reason: ncard is a genuine count once finiteness is asserted
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Lemma S8, p. 19

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering

namespace UFThreshold

/-- Lemma S8 (arXiv:2602.20238v2, p. 19). Under the standing hypotheses (S30):
(i) if `d_{k+1} ≥ 3 d_k + 4 b_k` for all `k ≥ 0` (the printed (S38) `d_{k+1} ≥ 4 d_k + 3 b_k` is
corrected here, as (S39)-(S40) are false under it), every inclusion-minimal edge set forcing
`e ∈ 𝒩_k` lies in `B_e(d_k/4)` and has exactly `2^k` edges (S39)-(S40);
(ii) if the printed (S38) `d_{k+1} ≥ 4 d_k + 3 b_k` holds for all `k ≥ 0` and the graph satisfies
the locality condition (S41), there are finitely many such sets, at most
`∏_{j<k} [Λ (b_{k-j-1} + d_{k-j-1}/2)^Δ]^{2^j}` (S42). -/
theorem lemma_S8 {V : Type*} (G : SimpleGraph V) (d b : ℕ → ℝ) (hdb : ScaleSeq d b) :
    ((∀ k, 3 * d k + 4 * b k ≤ d (k + 1)) →
      (∀ (k : ℕ) (e : G.edgeSet), ∀ N ∈ minimalConfigs G d b k e, N ⊆ edgeBall G e (d k / 4)) ∧
      (∀ (k : ℕ) (e : G.edgeSet), ∀ N ∈ minimalConfigs G d b k e, N.Finite ∧ N.ncard = 2 ^ k)) ∧
    ((∀ k, 4 * d k + 3 * b k ≤ d (k + 1)) →
      ∀ Λ Δ : ℝ, 0 < Λ → 0 < Δ → LocalityBoundReal G Λ Δ →
      ∀ (k : ℕ) (e : G.edgeSet), (minimalConfigs G d b k e).Finite ∧
        ((minimalConfigs G d b k e).ncard : ℝ) ≤ clusterProduct Λ Δ d b k) := by sorry

end UFThreshold
