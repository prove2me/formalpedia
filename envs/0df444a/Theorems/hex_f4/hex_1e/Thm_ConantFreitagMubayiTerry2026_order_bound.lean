-- Prove2me | Theorems.hex_f4.hex_1e.Thm_ConantFreitagMubayiTerry2026_order_bound
-- name    : ConantFreitagMubayiTerry2026.order_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:33:45.96187+00:00
-- url     : https://prove2.me/theorems/f41e3cc8-e800-5e27-a454-f8f15643da11
-- title:
--   The exponent bound n + t - 1 <= n^2 - 1
-- statement:
--   If n >= 1 and t <= n(n-1), then 2^(3^(n+t-1)) <= 2^(3^(n^2-1)).
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 3, proof of Corollary cor:orderbound

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem order_bound {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n * (n - 1)) :
    2 ^ (3 ^ (n + t - 1)) ≤ 2 ^ (3 ^ (n ^ 2 - 1)) := by sorry

end ConantFreitagMubayiTerry2026
