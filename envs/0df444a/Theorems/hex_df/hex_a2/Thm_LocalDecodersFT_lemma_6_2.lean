-- Prove2me | Theorems.hex_df.hex_a2.Thm_LocalDecodersFT_lemma_6_2
-- name    : LocalDecodersFT.lemma_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:58.905504+00:00
-- url     : https://prove2.me/theorems/dfa26f91-6bc9-5d40-a517-a68e83ad8edf
-- title:
--   Lemma 6.2 — filtering before the back wall
-- statement:
--   There exist constants for which the conclusion of Theorem 6.1 holds and, in addition, the following. Consider any of the four streaming decoders, any $L$ and any number of slices $K\le k_L$. For every finite spacetime fault history and every $k$-cluster $C$ of it with $k<K-1$:
--   1. all defects and messages sourced by $C$ are erased before reaching the back wall: in the run on $C$ alone, slice $K-1$ never holds a defect or a message;
--   2. they never interact with the defects or messages of any other cluster: wherever the run on $C$ alone has a defect or message, the run on the full history has the same defect, timer, messages and message timers there, and this activity region is disjoint from that of every other cluster.
--
--   The back wall therefore sees only clusters of level $K-1$ or higher, which is the renormalization behind Theorem 6.3.
--
--   Differences from the source:
--   - reading: defects and messages "sourced by" a cluster "never interact" with those of another cluster (undefined in the paper) → the run on C alone has no back-wall activity; the full run agrees with it on its activity region; activity regions of distinct clusters are disjoint; reason: the paper gives no proof beyond the proof of Theorem 6.1, which establishes exactly this single-cluster decoupling
--   - reading: the lemma refers to the constants of the proof of Theorem 6.1 → ∃ constants for which the conclusion of Theorem 6.1 holds and the lemma holds; reason: the lemma is stated for the decoders and parameters of Theorem 6.1
--   - reading: k_L: the smallest k such that a single-cluster history of initial diameter w_k can expand to support a logical operator or prevent termination → the smallest k such that some single-cluster history of diameter ≤ w_k, run alone with k+1 slices (slice k the back wall) and read out, still holds a defect after cleanout or has an activity region whose spatial projection contains the support of a non-trivial X-logical; reason: the paper's definition is informal (p. 58); this is the reading the proof of Theorem 6.1 uses (single-cluster runs with slice k as back wall)
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 6.2, p. 61

import Mathlib
import Definitions.hex_6d.hex_1f.Def_LocalDecodersFT_Streaming

namespace LocalDecodersFT

/-- Lemma 6.2 (filtering before the back wall; arXiv:2609.11457v2, p. 61), with the constants of
Theorem 6.1. There exist constants for which the conclusion of Theorem 6.1 holds and, in addition,
for each of the four streaming decoders, every system size `L` and every number of slices
`K ≤ k_L`: for every finite spacetime fault history `S` and every `k`-cluster `C` of `S` with
`k < K − 1`,
(a) in the run of the decoder on `C` alone, no defect or message is ever present in the back wall
    (slice `K − 1`) — all defects and messages sourced by `C` are erased before reaching it;
(b) wherever the run on `C` alone has a defect or a message (in any slice, at any time), the run
    on the full history `S` has the same defect, timer, messages and message timers there, and
    this activity region of `C` is disjoint from that of every other cluster of `S` — the
    activity sourced by `C` never interacts with that of any other cluster. -/
theorem lemma_6_2 :
    ∃ (pstar c cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs : ℕ),
      0 < pstar ∧ 0 < c ∧ 0 < cr ∧ 0 < C' ∧ 0 < α ∧ 0 < t0 ∧ SparsityParams β γ n ∧
      0 < q ∧ 0 < qs ∧ LifetimeBound pstar c cr C' α t0 β n q qs ∧
      ∀ (w : Which) (L : ℕ) [NeZero L] (K : ℕ),
        (K : ℕ∞) ≤ (streamingDecoder w L q qs t0 n).cutoff cr L β n →
        let F := streamingDecoder w L q qs t0 n
        let runOf : Finset F.Loc → ℕ → SState F.G.V F.G.Q F.Mc :=
          fun S => F.run K (F.histEvents (F.ind S))
        let act : Finset F.Loc → ℕ → ℕ → F.G.V → Prop :=
          fun S t k v => (runOf S t).s k v = true ∨ ∃ ch, (runOf S t).m k ch v = true
        ∀ (S : Finset F.Loc) (k : ℕ), k < K - 1 →
          ∀ C ∈ kClusters F.locDist β γ n S k,
            (∀ t v, (runOf C t).s (K - 1) v = false ∧ ∀ ch, (runOf C t).m (K - 1) ch v = false) ∧
            (∀ t k' v, k' < K → v ∈ F.G.sites → act C t k' v →
              (runOf S t).s k' v = (runOf C t).s k' v ∧ (runOf S t).τ k' v = (runOf C t).τ k' v ∧
              ∀ ch, (runOf S t).m k' ch v = (runOf C t).m k' ch v ∧
                (runOf S t).θ k' ch v = (runOf C t).θ k' ch v) ∧
            ∀ j, ∀ C₂ ∈ kClusters F.locDist β γ n S j, C₂ ≠ C →
              ∀ t k' v, k' < K → ¬ (act C t k' v ∧ act C₂ t k' v) := by sorry

end LocalDecodersFT
