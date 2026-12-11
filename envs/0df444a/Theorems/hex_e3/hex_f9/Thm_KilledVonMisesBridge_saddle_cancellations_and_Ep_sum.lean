-- Prove2me | Theorems.hex_e3.hex_f9.Thm_KilledVonMisesBridge_saddle_cancellations_and_Ep_sum
-- name    : KilledVonMisesBridge.saddle_cancellations_and_Ep_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:03:51.752814+00:00
-- url     : https://prove2.me/theorems/e3f98056-0fc6-5f6b-b04b-f4ee1cbcc6f6
-- title:
--   Saddle cancellations and Ep sum: Theorem 3.3: Exact second-order saddle cancellations at `(s, alpha) = (0, 0)`
-- statement:
--   Theorem 3.3: Exact second-order saddle cancellations at `(s, alpha) = (0, 0)`
--   and exact combination of `<N_t>/<D>` and `<(N - E D) d_t log K>/<D>` at `O(1/beta)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KilledVonMisesBridge.saddle_cancellations_and_Ep_sum` from `lean/KilledVonMisesBridge.lean` (`ARR-2026-1FPFA1TSMY9M3T9S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean#L254-L276

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem KilledVonMisesBridge.saddle_cancellations_and_Ep_sum (c0 s0 : Rat) :
    let C := 2 * c0 * c0 - 1
    let sinHalf := 2 * s0 * c0
    let m := -sinHalf / 2
    let N0 := 2 * C
    let D0 := (2 : Rat)
    let N_aa := -C
    let D_aa := (-1 : Rat)
    let N_ss := -5 * C - 2
    let D_ss := (-1 : Rat)
    let Nt_aa := -m
    let Nt_ss := -5 * m
    N0 - C * D0 = 0 ∧
    N_aa - C * D_aa = 0 ∧
    N_ss - C * D_ss = -2 * (4 * c0 * c0 - 1) ∧
    Nt_aa - m * D_aa = 0 ∧
    Nt_ss - m * D_ss = 2 * sinHalf ∧
    8 * c0 * c0 - (4 * c0 * c0 - 1) = 4 * c0 * c0 + 1 := by sorry
