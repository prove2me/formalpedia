-- Prove2me | Theorems.hex_e5.hex_c3.Thm_NetPriceDisc_Random_netp_singleswap
-- name    : NetPriceDisc.Random.netp_singleswap
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:57:43.372877+00:00
-- url     : https://prove2.me/theorems/e5c3ba0b-bd99-5a1d-ad7f-510a54fe86a8
-- title:
--   Walks on exactly k distinct vertices with a coincident arc pair (directed Erdos-Renyi walk expansion)
-- statement:
--   Let $1\le k<n$, $q\in[\tfrac1{n-k+1},1]$ and $w\in\{f,b\}^k$ (Bool-valued, `true` = backward step). For $v\in[n]^{k+1}$ with no consecutive repeats, let $d_w(v)$ be the number of distinct arcs among $a_t=(v_{t-1},v_t)$ if $w_t=f$ and $a_t=(v_t,v_{t-1})$ if $w_t=b$, $t=1..k$. Let $c(w)=\#\{s:\ 1\le s\le k-1,\ w_s\ne w_{s+1}\}$. Then $\sum_{v:\ |\mathrm{im}\,v|=k,\ d_w(v)<k} q^{d_w(v)}\le c(w)\,n^{\underline k}\,q^{k-1}$. (Proof idea: with exactly $k$ distinct vertices the only possible arc coincidence is $v_{s-1}=v_{s+1}$ with $w_s\ne w_{s+1}$, giving $d_w=k-1$; each such $s$ admits at most $n^{\underline k}$ walks.)
-- source:
--   child lemma of NetPriceDisc.Random.lemma_5_5_ii (p. 19, bound on E[1^T(G+G^T)^k 1]-2^k E[1^T G^k 1])

import Mathlib

theorem NetPriceDisc.Random.netp_singleswap (n k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool) :
    ∑ v : Fin (k + 1) → Fin n,
      (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card = k ∧
          (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card < k then
        q ^ (Finset.univ.image (fun t : Fin k =>
          if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0)
    ≤ (∑ s : Fin k, if h : s.val + 1 < k then (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1)
        else 0) * (n.descFactorial k : ℝ) * q ^ (k - 1) := by sorry
