-- Prove2me | Theorems.hex_fe.hex_be.Thm_ElliottHalberstam_sum_multiples_eq
-- name    : ElliottHalberstam.sum_multiples_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:52:33.327418+00:00
-- url     : https://prove2.me/theorems/febed4ef-7dac-5176-a1f3-768f56a32861
-- title:
--   Summing over the multiples of d
-- statement:
--   For $d \ge 1$, $Q \in \mathbb N$ and $g : \mathbb N \to \mathbb R$,
--   $$\sum_{1 \le q \le Q,\ d \mid q} g(q) = \sum_{1 \le k \le \lfloor Q/d \rfloor} g(dk).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L158-L173

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_multiples_eq {d : ℕ} (hd : 0 < d) (Q : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, g q = ∑ k ∈ Icc 1 (Q / d), g (d * k) := by sorry
