-- Prove2me | Theorems.hex_fc.hex_15.Thm_PIRLB_subkey_occupancy_moment
-- name    : PIRLB.subkey_occupancy_moment
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T16:44:41.312612+00:00
-- url     : https://prove2.me/theorems/fc15b4b3-dc21-5261-898e-48ddcabec320
-- title:
--   A moment bound for subkey prediction
-- statement:
--   Let $D$ be a uniform $n$-bit database and $Q$ an independent ordered batch of $k$ coordinates sampled with replacement. A predictor receives $t$ bits of deterministic leakage about $D$ and tries to output $D[Q]$. For its success probability $p$ and every positive integer $m$, $$p^m\le 2^t\left(\frac{1+\exp(-mk/n)}{2}\right)^n.$$
-- source:
--   Auxiliary lemma for an alternative proof of Hoover, Persiano and Yeo, Lemma 4.12, https://axhoover.com/papers/hpy26.pdf#page=40

import Definitions.hex_f3.hex_64.Def_PIRLB

namespace PIRLB

theorem subkey_occupancy_moment {n k t : ℕ} (hn : 0 < n)
    (A₁ : DB n → Fin (2 ^ t))
    (A₂ : Batch n k → Fin (2 ^ t) → Fin k → Bool)
    (m : ℕ) (hm : 0 < m) :
    (subkeySuccess A₁ A₂) ^ m ≤
      (2 : ℝ) ^ t * ((1 + Real.exp (-((m : ℝ) * k / n))) / 2) ^ n := by sorry

end PIRLB
