-- Prove2me | Theorems.hex_e7.hex_44.Thm_Han2026Stern_coro_parity
-- name    : Han2026Stern.coro_parity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:22:00.558509+00:00
-- url     : https://prove2.me/theorems/e744b1de-7523-5ffa-a250-d961e25e6cd3
-- title:
--   Corollary 3.3: H_m(Psi) is odd exactly when m is not 3 mod 4
-- statement:
--   For every m, the Hankel determinant of order m of Psi is odd if and only if m is not congruent to 3 modulo 4.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Corollary 3.3 (cor:parity)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem coro_parity (m : ℕ) : Odd (hankel psi m) ↔ m % 4 ≠ 3 := by
  sorry

end Han2026Stern
