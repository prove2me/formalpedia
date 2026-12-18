-- Prove2me | Theorems.hex_ea.hex_e7.Thm_ChoresWMMS_canonical_dyadic_gap
-- name    : ChoresWMMS.canonical_dyadic_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:21:44.121956+00:00
-- url     : https://prove2.me/theorems/eae7891e-8135-5bb8-bc01-73ff3d9d8f95
-- title:
--   Canonical instances: $v_i(e)>w_j\Rightarrow v_i(e)\ge 2w_j$, and $v_i(e)\le w_j\Rightarrow w_j=2^d v_i(e)$
-- statement:
--   In a canonical instance, item costs and agent weights form a single dyadic scale. This is used in Claim 6 (p. 12): "since $v_i(e_s)>v^\star_i(e_s)=w_p$, the definition of canonical instance implies that $v_i(e_s)\ge 2w_p$".
--
--   Let $I$ be a canonical instance (Definition 2). Every weight and every item cost is of the form $w_1/2^p$ with $p\in\mathbb N$. Then for every pair of agents $a_i,a_j$ and every item $e$:
--
--   1. if $v_i(e)>w_j$, then
--   $$v_i(e)\ \ge\ 2\,w_j ;$$
--   2. if $v_i(e)\le w_j$, then $w_j=2^d\,v_i(e)$ for some $d\in\mathbb N$, i.e. the weight is a power-of-two multiple of the cost.
--
--   Part 1 is the jump used in Claim 6 (with $w_p$ the weight of group $p$). Part 2 is the divisibility used in Claim 2, where an agent's remaining capacity is a multiple of each item she can take.
--
--   **Formalization Note.** The instance is `IsCanonical I` on agents `Fin n` and items `Fin m`. The weight of agent `0` is $w_1$, and $w_j$ is the weight of any agent.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4, p. 12, proof of Claim 6: 'Let v*_i(e_s) = w_p. Since v_i(e_s) > v*_i(e_s), the definition of canonical instance implies that v_i(e_s) >= 2w_p'; Definition 2 (pp. 7-8)

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

theorem canonical_dyadic_gap {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (i a : Fin n) (e : Fin m) :
    (I.w a < I.v i e → 2 * I.w a ≤ I.v i e) ∧
    (I.v i e ≤ I.w a → ∃ d : ℕ, I.w a = 2 ^ d * I.v i e) := by sorry

end ChoresWMMS
