-- Prove2me | Theorems.hex_f9.hex_28.Thm_EqualPay_lemma_4_5
-- name    : EqualPay.lemma_4_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:15.416452+00:00
-- url     : https://prove2.me/theorems/f9281066-c0ef-5246-9ace-1cb58b022e44
-- title:
--   Lemma 4.5 (Probability of Informativeness) — a fixed price vector is informative for at most an e^{−ℓ} fraction of G
-- statement:
--   For every integer $\ell\ge5$ and every $p\in\mathbb R^T$, the number of $\ell^2$-subsets $G$ of the $\ell^7$ agents for which $p$ is informative is at most $e^{-\ell}\binom{\ell^7}{\ell^2}$.
--
--   Differences from the source:
--   - encoding: probability over G uniform on the ℓ^2-subsets of A → number of such G divided by C(ℓ^7, ℓ^2) (counting form); reason: the uniform distribution on a finite set
--   - encoding: the instances I^(G), I' scaled by 1/ℓ^7 so that f ∈ [0,1] (p. 17) → the unscaled instances (f up to ℓ^7, costs 1/(2ℓ^3)); reason: the lemma's quantities (demand sets at the given prices, equilibria, ratios, the bounds ℓ^4/2 and 2ℓ^3) are those the paper computes unscaled
--   - encoding: agents 1..ℓ^7, T_i = {(i−1)ℓ^3+1, …, iℓ^3} → 0-based: action j ∈ Fin ℓ^10 belongs to agent ⌊j/ℓ^3⌋ ∈ Fin ℓ^7; reason: relabelling
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 4.5, p. 18

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS

set_option autoImplicit false

namespace EqualPay

open Classical in
/-- **Lemma 4.5** (Probability of Informativeness; arXiv:2601.15478v2, p. 18). Fix `p ∈ ℝ^T` and let `G` be
uniform over the `ℓ^2`-subsets of `A`. Then `P[p is informative w.r.t. G] ≤ exp(−ℓ)`.

**Formalization Note** Counting form: the number of `ℓ^2`-subsets `G` of the `ℓ^7` agents for which `p` is
informative is at most `exp(−ℓ) · C(ℓ^7, ℓ^2)`; `ℓ ≥ 5` (p. 16). -/
theorem lemma_4_5 (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (p : Fin (ℓ ^ 10) → ℝ) :
    (((HardXOS.subsets ℓ).filter fun G => HardXOS.IsInformative ℓ p G).card : ℝ) ≤
      Real.exp (-(ℓ : ℝ)) * ((ℓ ^ 7).choose (ℓ ^ 2) : ℝ) := by sorry

end EqualPay
