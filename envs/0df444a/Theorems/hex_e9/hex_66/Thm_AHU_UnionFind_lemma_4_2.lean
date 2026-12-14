-- Prove2me | Theorems.hex_e9.hex_66.Thm_AHU_UnionFind_lemma_4_2
-- name    : AHU.UnionFind.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:14.474564+00:00
-- url     : https://prove2.me/theorems/e9666cd1-3b98-5d67-a83e-869919f9e95f
-- title:
--   Lemma 4.2 — at most $n/2^r$ vertices have rank $r$
-- statement:
--   Let $\sigma$ be a sequence of UNION and FIND instructions on $n$ elements and let $s'$ be the forest obtained by executing the UNIONs of $\sigma$ (in order, by Algorithm 4.3, with tie-breaking tie). For every $r\ge0$ the number of vertices of rank $r$ (height $r$ in $s'$) is at most $n/2^r$.
--
--   Differences from the source:
--   - reading: rank: execute σ′ (σ without its FINDs) and take heights in the resulting forest → σ′ is executed with the same tie-breaking tie as σ (the m-th UNION of σ′ is the m-th UNION of σ); reason: with independent tie choices Lemma 4.3 fails (two singletons tie, σ links 1 under 2, σ′ links 2 under 1); the proof of Lemma 4.3 identifies the two forests' links
--   - generalization: σ a sequence executed by Algorithm 4.3 → any σ whose UNION subsequence σ′ is executable; reason: the lemma concerns only the forest of σ′; if σ is executable so is σ′
--   - generalization: Algorithm 4.3's tie rule (the 'wlg' of Fig. 4.19, i.e. the root of set i becomes the son at a tie) → every tie-breaking function tie : ℕ → Bool, the m-th UNION using tie m at a tie; reason: the printed rule is tie ≡ true; ties are 'broken arbitrarily' (p. 130), so every rule is covered
--   - encoding: elements and set names 1, …, n → Fin n (i ↦ i − 1); vertex v_i of the forest is element i; reason: 0-based indices; ELEMENT[i] = v_i is the identity because there are no INSERTs
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 4.2, p. 134

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank

namespace AHU.UnionFind

open Classical in
/-- **Lemma 4.2 (AHU 1974, p. 134).** There are at most `n/2^r` vertices of rank `r`.

The ranks are those of the forest `s'` obtained by executing σ′ (σ with its FINDs deleted), the
`m`-th UNION breaking a tie by `tie m`. -/
theorem lemma_4_2 {n : ℕ} (tie : ℕ → Bool) (σ : List (Instr n)) (s' : State n)
    (hs' : IsRankForest tie σ s') (r : ℕ) :
    ((Finset.univ.filter (fun v : Fin n => rank s' v = r)).card : ℝ) ≤ (n : ℝ) / 2 ^ r := by sorry

end AHU.UnionFind
