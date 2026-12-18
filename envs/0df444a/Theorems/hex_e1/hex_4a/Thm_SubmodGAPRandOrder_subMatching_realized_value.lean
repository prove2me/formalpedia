-- Prove2me | Theorems.hex_e1.hex_4a.Thm_SubmodGAPRandOrder_subMatching_realized_value
-- name    : SubmodGAPRandOrder.subMatching_realized_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:45:38.998967+00:00
-- url     : https://prove2.me/theorems/e14a199f-0950-5183-a343-cf4d6a348a4d
-- title:
--   Realized matching value dominates weighted tentative marginals
-- statement:
--   Let $M$ be the output of SubMatching on a bipartite graph with $n$ online vertices, using sampling length $t\ge n/2$ and a local fractional $\beta$-approximate matching subroutine, with $0\le\beta\le1$. Write $e_\ell$ for the tentative edge at round $\ell$ (the empty set for no draw), and $E_{>\ell}$ for all later tentative edges. Then
--   $$\mathbb E f(M)\ge\sum_{\ell=t+1}^{n}\frac{t}{\ell-1}\,\mathbb E[f(e_\ell\mid E_{>\ell})].$$
--
--   This inequality connects the availability of offline endpoints with the recurrence for the value of tentative edges.
-- source:
--   M. Klimm and M. Knaack, arXiv:2606.22520v1, proof of Theorem 4.1, p. 16, inequality preceding the application of Lemma 3.4, https://arxiv.org/pdf/2606.22520v1

import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open SubmodGAPRandOrder

theorem SubmodGAPRandOrder.subMatching_realized_value {n p : ℕ} (G : MatchingInstance n p)
    (msub : MatchSubroutine n p) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hsub : IsMatchApproxSubroutine msub β) (t : ℕ) (ht : n ≤ 2*t) :
    (∑ ℓ ∈ Finset.Icc (t+1) n, (t:ℝ)/((ℓ:ℝ)-1) *
      expect (matchRunDist G msub t) (fun r =>
        setMarginal G.f (yAt t r.1 r.2.2 ℓ) (yAfter t r.1 r.2.2 ℓ))) ≤
      expect (matchRunDist G msub t) (fun r => G.f (alg3Out t r)) := by sorry
