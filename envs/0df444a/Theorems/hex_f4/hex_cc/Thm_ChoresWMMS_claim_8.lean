-- Prove2me | Theorems.hex_f4.hex_cc.Thm_ChoresWMMS_claim_8
-- name    : ChoresWMMS.claim_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:11.763135+00:00
-- url     : https://prove2.me/theorems/f4cc236f-1f86-574e-b3ef-9f2e8b1c4d61
-- title:
--   Claim 8 — induction step of the capped proxy bound (corrected: index range and interval)
-- statement:
--   Inside the proof by contradiction of Lemma 1: on a canonical instance, for a run of Algorithm 1 and a choice of last-to-exit agents, let $e_h$ be the first unallocated item, $p$ the largest group with $L_p\le h-1$, and $N^*=[r_1,\dots,r_t]$ the delegating list built from groups $1,\dots,p$ (so $a_{r_t}$ is the last agent of $G_1\cup\dots\cup G_p$ to be active). For every $i\in\{2,\dots,t-1\}$: if inequality (2), $\sum_{j<i'}v^*_{r_j}([d_{r_j}+1,d_{r_{j+1}}])+v^*_{r_{i'}}([d_{r_{i'}}+1,L_{r_{i'+1}}])-\sum_{j<i'}Y_j\le$ (the same with every term capped at $w_{r_{i'+1}}$) $<3W_1+\dots+3W_{r_{i'+1}-1}$, holds for every $i'<i$, then it holds for $i$.
--
--   Differences from the source:
--   - correction: i ∈ {2, …, r_t − 1} → i ∈ {2, …, t − 1}; reason: i indexes the delegating list r_1..r_t (the displayed inequality uses r_{i+1}, defined only for i ≤ t − 1); p. 15 completes the induction up to t
--   - correction: 'for the valuation v*_i(·) and items [d_{r_i}, L_{r_{i+1}}]' → v*_{r_i} on [d_{r_i} + 1, L_{r_{i+1}}]; reason: the displayed inequalities of Claim 8 and (2) use v*_{r_i}([d_{r_i}+1, L_{r_{i+1}}]), as does B.2 (S_j = [d_{r_j}+1, L_{r_{j+1}}])
--   - reading: Claim stated inside the proof by contradiction of Lemma 1 (e_h the first unallocated item, p the largest group index with L_p ≤ h − 1) → these are explicit hypotheses IsFirstUnallocated own h and IsLastGroupBefore I h p; reason: proof-internal claim carries its context (trap 25); by Theorem 3 these hypotheses never hold, as the paper's proof by contradiction implies
--   - reading: 'construct N* where a_{r_t} is the last agent who is active in G_1 ∪ ⋯ ∪ G_p' → N* is the construction of p. 10 run over groups 1..p (delegatingGroups … p); reason: the construction keeps the agent with the largest f last, so a_{r_t} is the last agent of G_1..G_p to be active
--   - encoding: the allocation computed by Algorithm 1 (remaining ties broken arbitrarily) → every run own satisfying IsAlgorithm1Run (all tie-breaks); an item whose N_h is empty stays unallocated (own e = none); reason: arbitrary tie-breaks are universally quantified; the paper proves N_h is never empty, so the convention only fixes a case the paper excludes
--   - reading: a_i is 'the' agent of G_i who becomes inactive last; d_i = argmax_h {v_i(e_h) > w_i}; f_i the round a_i becomes inactive → any choice del of a last-to-exit agent per group (IsLastToExit); d_i = 0 if no item costs a_i more than w_i; f_i = m if a_i never becomes inactive; reason: ties among agents are not resolved by the paper, so every choice is covered; d_i = 0 is consistent with d_i ≤ L_i and L_1 = 0; the paper is silent on agents that never exit, and m keeps Φ_i inside [1, m]
--   - encoding: L_{r_{i+1}} an integer → ⌊L_{r_{i+1}}⌋₊; reason: L_r is an integer on canonical instances
-- source:
--   arXiv:2510.06581v2, Claim 8, p. 15 (proof in Appendix B.2, pp. 30-31)

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Claim 8 (arXiv:2510.06581v2, p. 15; corrected index range and interval), inside the proof by
contradiction of Lemma 1: `e_h` is the first unallocated item of a run, `p` the largest group
with `L_p ≤ h − 1`, and `N* = [r_1,…,r_t]` is built from the groups `1,…,p` (so `a_{r_t}` is the
last agent of `G_1 ∪ ⋯ ∪ G_p` to be active). For `i ∈ {2,…,t−1}`, if inequality (2) holds at
every `i' < i`, it holds at `i`. -/
theorem claim_8 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del)
    (h p : ℕ) (hh : IsFirstUnallocated own h) (hp : IsLastGroupBefore I h p) (i : ℕ)
    (hi2 : 2 ≤ i)
    (hit : i + 1 ≤ (delegatingGroups (lastExpensive I del) (exitOfGroup I own del) p).length)
    (hprev : ∀ i', 1 ≤ i' → i' < i → delegInequality I own del
      (delegatingGroups (lastExpensive I del) (exitOfGroup I own del) p) i') :
    delegInequality I own del
      (delegatingGroups (lastExpensive I del) (exitOfGroup I own del) p) i := by sorry

end ChoresWMMS
