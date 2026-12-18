-- Prove2me | Theorems.hex_e9.hex_d9.Thm_DuelingMultiPieces_lemma_9
-- name    : DuelingMultiPieces.lemma_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:54.781733+00:00
-- url     : https://prove2.me/theorems/e9d9fc0a-85a7-5cc4-9ca2-90506f355d07
-- title:
--   Lemma 9 — Stackelberg values against the unspiked and the spiked densities
-- statement:
--   Let $k\ge2$ and let Alice's density be uniform. In the k-cut game, Alice's Stackelberg value against a Bob with density $\sigma^k_0$ equals $2/3$, and against a Bob with density $\sigma^k_{w;z}$ it is at least $2/3+\frac{4}{27k}w$, for every $z\in[5/6,11/12]$ and $w\in(0,1/48]$.
--
--   Differences from the source: none.
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 9, p. 45

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_e2.hex_7a.Def_DuelingMultiPieces_SpikedDensities

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Lemma 9** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Lemma 9, p. 45). Suppose Alice's value density is uniform. Her Stackelberg
value in the k-cut game for `k ≥ 2` against a Bob with value density `σ^k_0` is `2/3`, while against
a Bob with valuation `σ^k_{w;z}` for every `z ∈ [5/6, 11/12]` and `w ∈ (0, 1/48]` it is at least
`2/3 + 4w/(27k)`.

**Formalization Note.** Alice's uniform density is `fun _ => 1`; the Stackelberg value is
`u*_A(k) = stackValue (kCutGame k)` (ties in Alice's favour), `σ^k_0 = sigma0 k`,
`σ^k_{w;z} = sigmaSpike k w z` (Definition 2, p. 43). -/
theorem lemma_9 (k : ℕ) (hk : 2 ≤ k) :
    stackValue (kCutGame k) (fun _ => 1) (sigma0 k) = 2 / 3 ∧
      ∀ z w : ℝ, z ∈ Icc (5 / 6 : ℝ) (11 / 12) → w ∈ Ioc (0 : ℝ) (1 / 48) →
        2 / 3 + 4 * w / (27 * (k : ℝ)) ≤ stackValue (kCutGame k) (fun _ => 1) (sigmaSpike k w z) := by sorry

end DuelingMultiPieces
