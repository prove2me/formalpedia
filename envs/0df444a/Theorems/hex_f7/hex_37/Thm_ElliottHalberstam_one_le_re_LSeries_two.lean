-- Prove2me | Theorems.hex_f7.hex_37.Thm_ElliottHalberstam_one_le_re_LSeries_two
-- name    : ElliottHalberstam.one_le_re_LSeries_two
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:03:32.027534+00:00
-- url     : https://prove2.me/theorems/f737c7ce-75bb-51da-8521-fc046ad02a9f
-- title:
--   A lower bound at s = 2 for non-negative coefficients
-- statement:
--   Let $a$ be an arithmetic function with $a(n) \ge 0$, $a(1) = 1$ and $\sum a(n)n^{-s}$ convergent for $\operatorname{Re} s > 1$. Then
--   $$\operatorname{Re}\sum_{n \ge 1}\frac{a(n)}{n^2} \ge 1.$$
--
--   _Role:_ the base point of the Taylor expansion in Estermann's argument.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelRealZeros.lean#L55-L72

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.one_le_re_LSeries_two (a : ArithmeticFunction ℂ) (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) : 1 ≤ (LSeries ↗a 2).re := by sorry
