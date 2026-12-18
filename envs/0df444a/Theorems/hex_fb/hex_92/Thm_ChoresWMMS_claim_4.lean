-- Prove2me | Theorems.hex_fb.hex_92.Thm_ChoresWMMS_claim_4
-- name    : ChoresWMMS.claim_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:07.354661+00:00
-- url     : https://prove2.me/theorems/fb92f60d-5cae-55e9-9b56-2bc243ac710d
-- title:
--   Claim 4 — the delegating agents have increasing d and f
-- statement:
--   On a canonical instance, for every run and every choice of last-to-exit agents, the delegating list $N^*=[r_1,\dots,r_t]$ (built from all $k$ groups) satisfies $d_{r_i}<d_{r_j}$ and $f_{r_i}<f_{r_j}$ for all $t\ge j>i>0$.
--
--   Differences from the source:
--   - encoding: the allocation computed by Algorithm 1 (remaining ties broken arbitrarily) → every run own satisfying IsAlgorithm1Run (all tie-breaks); an item whose N_h is empty stays unallocated (own e = none); reason: arbitrary tie-breaks are universally quantified; the paper proves N_h is never empty, so the convention only fixes a case the paper excludes
--   - reading: a_i is 'the' agent of G_i who becomes inactive last; d_i = argmax_h {v_i(e_h) > w_i}; f_i the round a_i becomes inactive → any choice del of a last-to-exit agent per group (IsLastToExit); d_i = 0 if no item costs a_i more than w_i; f_i = m if a_i never becomes inactive; reason: ties among agents are not resolved by the paper, so every choice is covered; d_i = 0 is consistent with d_i ≤ L_i and L_1 = 0; the paper is silent on agents that never exit, and m keeps Φ_i inside [1, m]
--   - reading: step 3: 'for all i, j ∈ N*, i < j, if d_i ≥ d_j, set N* ← N* \ {i}' → every x ∈ N* that has some y ∈ N* with x < y and d_x ≥ d_y is removed (simultaneously); reason: literal reading; after step 2 only the newly added element can create such pairs, so sequential and simultaneous removal agree
-- source:
--   arXiv:2510.06581v2, Claim 4, p. 10

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

/-- Claim 4 (arXiv:2510.06581v2, p. 10): the delegating agents `N* = {a_{r_1},…,a_{r_t}}` have
strictly increasing `d_{r_i}` and `f_{r_i}`: `d_{r_i} < d_{r_j}` and `f_{r_i} < f_{r_j}` for all
`t ≥ j > i > 0`. -/
theorem claim_4 {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (del : ℕ → Fin n) (hdel : IsLastToExit I own del) (i j : ℕ) (hi : 0 < i) (hij : i < j)
    (hjt : j ≤ (delegatingGroups (lastExpensive I del) (exitOfGroup I own del)
      (numGroups I)).length) :
    let D := delegatingGroups (lastExpensive I del) (exitOfGroup I own del) (numGroups I)
    lastExpensive I del (delegAt D i) < lastExpensive I del (delegAt D j) ∧
      exitOfGroup I own del (delegAt D i) < exitOfGroup I own del (delegAt D j) := by sorry

end ChoresWMMS
