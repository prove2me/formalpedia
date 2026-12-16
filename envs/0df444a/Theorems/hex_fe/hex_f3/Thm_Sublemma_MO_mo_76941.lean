-- Prove2me | Theorems.hex_fe.hex_f3.Thm_Sublemma_MO_mo_76941
-- name    : Sublemma.MO.mo_76941
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:39.701372+00:00
-- url     : https://prove2.me/theorems/fef31a53-d032-53e7-a627-93e8fb78dde5
-- title:
--   When parity colors a cycle properly
-- statement:
--   For $n>0$, each index $0\le i<n$ has parity different from its cyclic successor $(i+1)\bmod n$ if and only if $n$ is even.
-- source:
--   https://mathoverflow.net/questions/76941

import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_76941 : ∀ n : ℕ, 0 < n →
  ((∀ i : ℕ, i < n → i % 2 ≠ ((i+1) % n) % 2) ↔ n % 2 = 0) := by sorry
end Sublemma.MO
