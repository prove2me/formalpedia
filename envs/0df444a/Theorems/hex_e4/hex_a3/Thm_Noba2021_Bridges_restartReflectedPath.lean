-- Prove2me | Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
-- name    : Noba2021.Bridges.restartReflectedPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:20:50.164654+00:00
-- url     : https://prove2.me/theorems/e4a31911-ca9d-5e26-829a-75689d53d493
-- title:
--   Restart preserves band and cash contact
-- statement:
--   Subtracting both cumulative cash values at the restart leaves the same subsequent workload and cash contact measures.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_05.hex_32.Thm_Noba2021_Bridges_stieltjesRestart
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.restartReflectedPath (Y : ℝ → ℝ) (s b : ℝ) (L R : StieltjesFunction ℝ)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 b)
    (hL : L.measure {t | Y t-L t+R t < b} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0) :
    let Z := fun t => Y (max s t) + (-L s + R s)
    ∃ U V : StieltjesFunction ℝ,
      (∀ t ≤ s, U t = 0 ∧ V t = 0) ∧
      (∀ t ≥ s, U t = L t-L s ∧ V t = R t-R s) ∧
      (∀ t, Z t-U t+V t ∈ Icc 0 b) ∧
      U.measure {t | Z t-U t+V t < b} = 0 ∧
      V.measure {t | 0 < Z t-U t+V t} = 0 := by sorry
