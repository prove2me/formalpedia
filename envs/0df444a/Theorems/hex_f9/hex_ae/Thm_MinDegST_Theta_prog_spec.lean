-- Prove2me | Theorems.hex_f9.hex_ae.Thm_MinDegST_Theta_prog_spec
-- name    : MinDegST.Theta.prog_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:41.055909+00:00
-- url     : https://prove2.me/theorems/f9aea84e-791d-50fb-bf78-e452726bfaed
-- title:
--   Specification of the θ-molecular decomposition program
-- statement:
--   Let `es` list at most $n$ edges on the vertices $0,\dots,n-1$, and suppose `T`, `P`, `S` give for every root a breadth-first rooted structure of the resulting adjacency lists. Let $k,\theta\le n$ and let the initial state hold the input length $4+2|es|$ in register 0, then $n,k,\theta,|es|$ and the edge endpoints, zeros beyond, with all registers bounded by $1000(n+2)$. Then the program terminates within $1000n+1000$ steps, all values staying within that bound, with register 0 holding the length of the encoding of the molecule list for all roots below $n$, and the following registers holding that encoding.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.3

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5d.hex_1c.Def_MinDegST_ThetaProgram

namespace MinDegST.Theta

open MinDegST.RAM

theorem prog_spec (n k θ : ℕ) (es : List (ℕ × ℕ)) (T : ℕ → List ℕ) (P S : ℕ → ℕ → ℕ)
    (I : Inst n (adjOf es) T P S) (hk : k ≤ n) (hθ : θ ≤ n) (hm : es.length ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (σ : Regs)
    (h0 : σ 0 = ((4 + 2 * es.length : ℕ) : ℤ)) (h1 : σ 1 = (n : ℤ)) (h2 : σ 2 = (k : ℤ))
    (h3 : σ 3 = (θ : ℤ)) (h4 : σ 4 = (es.length : ℤ))
    (hinp : ∀ i (hi : i < es.length), σ (5 + 2 * i) = (es[i].1 : ℤ) ∧
      σ (6 + 2 * i) = (es[i].2 : ℤ))
    (hz : ∀ a, 4 + 2 * es.length < a → σ a = 0) (hb : Bounded (1000 * (n + 2)) σ) :
    Runs (1000 * (n + 2)) prog σ (fun t σ' => t ≤ 1000 * n + 1000 ∧
      σ' 0 = ((encode (outUpto T P S θ n)).length : ℤ) ∧
      ∀ i (hi : i < (encode (outUpto T P S θ n)).length),
        σ' (i + 1) = (encode (outUpto T P S θ n))[i]) := by sorry

end MinDegST.Theta
