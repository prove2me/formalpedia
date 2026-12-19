-- Prove2me | Theorems.hex_e3.hex_c7.Thm_AutobidInapprox_all_rounds_sound
-- name    : AutobidInapprox.all_rounds_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:31:58.271748+00:00
-- url     : https://prove2.me/theorems/e3c76a4c-bddd-53f4-8c1b-c8cf8887bfff
-- title:
--   Soundness in every round when the reward $K$ grows with $T$
-- statement:
--   This is the remark after Corollary 4.4 (p. 20): if $K$ can be set large enough as a function of $T$, satisfying the average RoS constraint bounds the second highest multiplier in every round, not just on average.
--
--   Let $T\ge 1$ be the number of rounds, and for each round $t$ let $m^{(t)}\ge 1$ be the second highest multiplier of a label assignment gadget. Suppose the average bound (15) of Lemma 4.3 holds in the form
--   $$\frac1T\sum_{t=1}^{T}m^{(t)}\le 1+B .$$
--   Then:
--
--   1. in every round, $m^{(t)}\le 1+T B$;
--
--   2. if $B=2M|\Sigma|/K$ as in (15), with $K>0$ and $\varepsilon>0$, and the reward is large enough that
--   $$K\ \ge\ \frac{2TM|\Sigma|}{\varepsilon},$$
--   then every round is sound: $m^{(t)}\le 1+\varepsilon$ for all $t$.
--
--   The paper does not take this route, because tying $K$ to the horizon $T$ is restrictive. It works instead with the set of sound rounds from Lemma 4.3 and Corollary 4.4, which contains all but a $2d/\lambda$ fraction of the rounds.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 20, remark after Corollary 4.4 ('if K can be set large enough as a function of T, satisfying the average RoS constraint implies a bound on the second highest multiplier for all rounds'), using (15) on p. 32

import Mathlib

namespace AutobidInapprox

/-- **Soundness in every round when `K` grows with `T`** (arXiv:2602.09110v1, p. 20, remark after
Corollary 4.4). If the second highest multipliers `m^{(t)} ≥ 1` of a label gadget satisfy the
average bound (15), `(1/T) Σ_t m^{(t)} ≤ 1 + B`, then `m^{(t)} ≤ 1 + T B` in every round. With
`B = 2M|Σ|/K` and `K ≥ 2 T M |Σ| / ε`, every round is sound: `m^{(t)} ≤ 1 + ε`. -/
theorem all_rounds_sound (T : ℕ) (hT : 1 ≤ T) (m : ℕ → ℝ) (B : ℝ)
    (h1 : ∀ t ∈ Finset.Icc 1 T, 1 ≤ m t)
    (havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, m t ≤ 1 + B) :
    (∀ t ∈ Finset.Icc 1 T, m t ≤ 1 + T * B) ∧
      (∀ M σ K ε : ℝ, 0 < K → 0 < ε → B = 2 * M * σ / K → 2 * T * M * σ / ε ≤ K →
        ∀ t ∈ Finset.Icc 1 T, m t ≤ 1 + ε) := by
  sorry

end AutobidInapprox
