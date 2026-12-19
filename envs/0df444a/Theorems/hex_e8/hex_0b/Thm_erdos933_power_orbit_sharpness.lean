-- Prove2me | Theorems.hex_e8.hex_0b.Thm_erdos933_power_orbit_sharpness
-- name    : erdos933_power_orbit_sharpness
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:47:15.663118+00:00
-- url     : https://prove2.me/theorems/e80bf9d6-ca77-55f3-ba98-9809862b6a63
-- title:
--   Power-orbit collision sharpness theorem for Erdos 933
-- statement:
--   Proves that the limsup condition of Erdos 933 implies arbitrarily large consecutive pairs with small cofactors in 2^a u + 1 = 0 mod 3^b or 3^b u + 1 = 0 mod 2^a.

import Mathlib

open Filter
open scoped Topology

theorem erdos933_power_orbit_sharpness : atTop.limsup (fun n : ℕ ↦
      ((((2 ^ padicValNat 2 (n * (n + 1)) * 3 ^ padicValNat 3 (n * (n + 1)) : ℕ) : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) : EReal)) = ⊤ →
  ∀ C N : ℕ, ∃ a b u : ℕ, 0 < u ∧
    ((N ≤ 2 ^ a * u ∧ 3 ^ b ∣ 2 ^ a * u + 1 ∧ C * u * (a + Nat.log 2 u + 1) < 3 ^ b) ∨
     (N ≤ 3 ^ b * u ∧ 2 ^ a ∣ 3 ^ b * u + 1 ∧ C * u * (2 * b + Nat.log 2 u + 1) < 2 ^ a)) := by sorry
