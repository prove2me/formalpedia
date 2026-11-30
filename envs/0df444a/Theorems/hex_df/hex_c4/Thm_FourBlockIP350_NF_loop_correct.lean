-- Prove2me | Theorems.hex_df.hex_c4.Thm_FourBlockIP350_NF_loop_correct
-- name    : FourBlockIP350.NF.loop_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:21:04.900058+00:00
-- url     : https://prove2.me/theorems/dfc46c66-cd00-4c27-9f5f-03b2979906ba
-- title:
--   Graver-best augmentation reaches an optimum within its iteration budget
-- statement:
--   Let `bs` be any best-step oracle meeting `BSSpec`. Let $Q$ be a bounded generalized $n$-fold program with $K\times K$ blocks whose entries are bounded by $\Delta$. Let $G\ge G(K,\Delta)$ (the Graver $\ell_1$ bound), let the padding have length at least $\mathrm{dpNeed}(K,\Delta,G)$, and let `pows` be a list of positive step lengths that contains every power of two $2^j$ not exceeding some box width $u_c-\ell_c$. Run the augmentation loop from a feasible point $z_0$ for at least
--   $$2\,(nK)\,(G+1)\,\bigl(\lfloor\log_2 W\rfloor+2\bigr)$$
--   iterations, where $W=\sum_j |c_j|(u_j-\ell_j)$. In each iteration it moves to the best point $z+\lambda g$ over $\lambda\in$ `pows` and oracle steps $g$. Then the loop returns an optimal solution of $Q$.
--
--   Each round reduces the optimality gap by a factor $1-\frac{1}{2nK(G+1)}$. This is the convergence analysis of Graver-best augmentation used in Theorem 2.8.
-- source:
--   Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5; Graver-best augmentation for generalized n-fold IPs: Eisenbrand–Hunkenschröder–Klein, arXiv:1802.06289, Section 3

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec

namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
theorem loop_correct (bs : BS) (hbs : BSSpec bs) {K n Δ : ℕ} (Q : BoundedNFold K n)
    (hQ : Q.blocks.Bounded Δ) (G : ℕ) (hG : graverBound K Δ ≤ G)
    (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length)
    (pows : List ℤ) (hpos : ∀ lam ∈ pows, 0 < lam)
    (hpows : ∀ j : ℕ, (∃ c, (2 : ℤ) ^ j ≤ Q.upper c - Q.lower c) → (2 : ℤ) ^ j ∈ pows)
    (iters : List Unit)
    (hiters : 2 * (n * K) * (G + 1) *
      (Nat.size (∑ j, |Q.c j| * (Q.upper j - Q.lower j)).toNat + 1) ≤ iters.length)
    (z0 : LocalCol K n → ℤ) (hz0 : Feasible Q.program z0) :
    ∃ z : LocalCol K n → ℤ, augLoop bs (instData Q) G pad pows iters (vecOf z0) = vecOf z ∧
      Optimal Q.program z := by sorry

end FourBlockIP350.NF
