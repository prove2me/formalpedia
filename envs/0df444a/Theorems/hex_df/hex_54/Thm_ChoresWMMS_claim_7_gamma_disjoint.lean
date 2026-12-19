-- Prove2me | Theorems.hex_df.hex_54.Thm_ChoresWMMS_claim_7_gamma_disjoint
-- name    : ChoresWMMS.claim_7_gamma_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:35:51.527922+00:00
-- url     : https://prove2.me/theorems/df54f625-3401-572e-8799-5a928edc4386
-- title:
--   Claim 7 proof: $L_{i+1}\ge 2(L_i+n_i)$, so the $\gamma$-intervals $[L_i+1,L_i+n_i]$ are disjoint
-- statement:
--   This is the disjointness step for the $\gamma$-labels in the proof of Claim 7 (Section 4.2).
--
--   Let $(N,M,w,v)$ be a canonical instance. Its distinct weights are $w_1>w_2>\dots>w_k$; group $G_r$ has $n_r$ agents of weight $w_r$ and total weight $W_r=n_rw_r$. Let
--   $$L_r=\frac{\sum_{j<r}W_j}{w_r}$$
--   be the thresholds of Section 4. For every $1\le i<k$:
--
--   1. consecutive group weights at least halve: $2w_{i+1}\le w_i$;
--   2. the thresholds at least double, together with the group sizes:
--   $$L_{i+1}\;\ge\;2\,(L_i+n_i);$$
--   3. consequently, the index intervals $[L_i+1,\,L_i+n_i]$ and $[L_{i+1}+1,\,L_{i+1}+n_{i+1}]$ are disjoint: no integer $h$ lies in both.
--
--   The paper writes this as "$L_{i+1}+1 = \sum_{j<i+1}W_j/w_{i+1}+1 > 2(L_i+n_i)$, so $[L_i+1,L_i+n_i]\cap[L_{i+1}+1,L_{i+1}+n_{i+1}]=\emptyset$ and no item is labeled twice". It guarantees that the $\gamma$-labeled sets $S^i_\gamma=[L_i+1,L_i+n_i]$ in the proofs of Claims 7 and 8 are pairwise disjoint.
--
--   **Formalization Note** Groups, $w_r$, $n_r$, $W_r$ and $L_r$ are `groupWeight`, `groupSize`, `groupTotal` and `threshold` of `Def_ChoresWMMS_Alg` (1-based group indices, $k$ = `numGroups I`); intervals are compared with a natural index $h$ cast to $\mathbb R$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 14, proof of Claim 7: 'For each i in {r_1,...,r_2 - 1}, the items [L_i + 1, L_i + n_i] are labeled gamma ... Since L_{i+1} + 1 = sum_{j<i+1} W_j / w_{i+1} + 1 > 2(L_i + n_i), we have [L_i + 1, L_i + n_i] cap [L_{i+1} + 1, L_{i+1} + n_{i+1}] = emptyset and no item is labeled twice'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem claim_7_gamma_disjoint {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (i : ℕ) (hi : 1 ≤ i) (hik : i + 1 ≤ numGroups I) :
    2 * groupWeight I (i + 1) ≤ groupWeight I i ∧
    2 * (threshold I i + groupSize I i) ≤ threshold I (i + 1) ∧
    ∀ h : ℕ, ¬ ((threshold I i + 1 ≤ h ∧ (h : ℝ) ≤ threshold I i + groupSize I i) ∧
      (threshold I (i + 1) + 1 ≤ h ∧ (h : ℝ) ≤ threshold I (i + 1) + groupSize I (i + 1))) := by sorry

end ChoresWMMS
