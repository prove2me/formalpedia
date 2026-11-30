-- Prove2me | Theorems.hex_dc.hex_07.Thm_GRH_centered_moebius_log_moment_series_converges_below_one_half
-- name    : GRH.centered_moebius_log_moment_series_converges_below_one_half
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-27T07:52:49.032503+00:00
-- url     : https://prove2.me/theorems/dc075733-a4ad-495a-b1aa-86b9b3f4b395
-- title:
--   Convergence below one half of the centered Möbius logarithmic moment series
-- statement:
--   Open analytic estimate. At each fixed positive modulus and reduced residue, prove convergence of the series with terms M_k t^k/k! for every 0<t<1/2. Each individual M_k is finite by the all-orders logarithmic estimate. This condition asks for control as k varies.
-- source:
--   Supporting the centered Möbius bilinear bound requested at https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006 .

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments

open GRH.LogMoments

theorem GRH.centered_moebius_log_moment_series_converges_below_one_half :
    ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ t : ℝ, 0 < t → t < 1/2 →
      Summable (fun k : ℕ => moment q a k * t^k / (k.factorial : ℝ)) := by sorry
