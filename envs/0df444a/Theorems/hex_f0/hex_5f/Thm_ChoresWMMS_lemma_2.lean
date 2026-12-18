-- Prove2me | Theorems.hex_f0.hex_5f.Thm_ChoresWMMS_lemma_2
-- name    : ChoresWMMS.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:01.530217+00:00
-- url     : https://prove2.me/theorems/f05f2aea-351c-5e99-863a-43cb18449d73
-- title:
--   Lemma 2 — every agent's WMMS equals her weight in the Theorem 4 instance (corrected: M_i^2 cost)
-- statement:
--   For $0<\epsilon<1$ and every integer $k>4/\epsilon^2$, in the instance of Theorem 4 every agent's WMMS equals her weight: $\mathrm{WMMS}_i=w_i$.
--
--   Differences from the source:
--   - correction: p. 16: a group-i agent pays 2^{i−2}/(2n_i) = w_i on M_i^2 (the formula equals w_i/2) → a group-i agent pays w_i on M_i^2 (T4.cost); reason: Figure 2 (bar w_i over M_i^2), Lemma 2's partition (each agent of G_i gets one item of M_i^2 at cost equal to her weight), Property 2 (v_{i+1}(e') = w_{i+1} > w_{i+1}/2 on M^2_{i+1}) and Claim 13's estimate v_p(M_p^2) = 2^{p−2} all use w_i; with w_i/2 Property 2 fails
--   - reading: 'let k > 4/ϵ² be a sufficiently large integer' → every integer k > 4/ϵ² (with the implied instance [NeZero k]); reason: the proof uses only k > 4/ϵ² and Δ = 2^k (planning decision)
--   - encoding: arbitrary partitions M_i = M_i^1 ∪ M_i^2 and arbitrary T_i ⊆ M_i^1 → M_i^1 and M_i^2 are separate index blocks and T_i is the first |T_i| items of M_i^1; reason: all choices give isomorphic instances
-- source:
--   arXiv:2510.06581v2, Lemma 2, p. 17

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

/-- Lemma 2 (arXiv:2510.06581v2, p. 17): in the instance of Theorem 4 built for `0 < ϵ < 1` and an
integer `k > 4/ϵ²`, every agent's WMMS equals her weight, `WMMS_i = w_i`. -/
theorem lemma_2 (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (a : T4Agent k) :
    WMMS (thm4Instance k) a = (thm4Instance k).w a := by sorry

end ChoresWMMS
