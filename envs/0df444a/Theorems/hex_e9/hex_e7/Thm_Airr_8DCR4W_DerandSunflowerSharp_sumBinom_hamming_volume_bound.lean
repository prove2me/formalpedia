-- Prove2me | Theorems.hex_e9.hex_e7.Thm_Airr_8DCR4W_DerandSunflowerSharp_sumBinom_hamming_volume_bound
-- name    : Airr_8DCR4W.DerandSunflowerSharp.sumBinom_hamming_volume_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:00:44.514029+00:00
-- url     : https://prove2.me/theorems/e9e706c2-ae26-5413-a128-755c7f9addbf
-- title:
--   Sum Binom hamming volume bound: **Universal Hamming-Volume Upper Bound (`k <= r`, 0 Classical.choice!):**
-- statement:
--   **Universal Hamming-Volume Upper Bound (`k <= r`, 0 Classical.choice!):**
--       `k^k * r^(r - k) * sumBinom r k <= (r + k)^r`.
--       Dividing by `k^k * r^(r - k)` yields `M_k(r, 1/2) <= (r/k)^k * (1 + k/r)^r <= (e*r/k)^k`,
--       which proves the growing-`t` ALWZ dichotomy (`M_k(r, 1/2) = w^{o(1)} << w` at
--       `r = Theta(log w)`, `t = Theta(log w / log log w)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.sumBinom_hamming_volume_bound` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L1199-L1246

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.sumBinom_hamming_volume_bound (r k : Nat) (hkr : k ≤ r) :
    k ^ k * r ^ (r - k) * sumBinom r k ≤ (r + k) ^ r := by sorry
