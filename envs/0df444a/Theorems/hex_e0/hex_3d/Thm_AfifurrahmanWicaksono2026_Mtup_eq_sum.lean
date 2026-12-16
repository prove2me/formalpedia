-- Prove2me | Theorems.hex_e0.hex_3d.Thm_AfifurrahmanWicaksono2026_Mtup_eq_sum
-- name    : AfifurrahmanWicaksono2026.Mtup_eq_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:53.242696+00:00
-- url     : https://prove2.me/theorems/e03d619e-122e-5389-ac03-9822b77b2d5e
-- title:
--   M(H) as a sum over square products
-- statement:
--   M(H) = sum over 1 <= q, r <= H with qr a perfect square of (2H + 1 - 2 sqrt(qr)).
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Section 4, eqn:Mqr

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem Mtup_eq_sum (H : ℕ) :
    (Mtup H : ℤ) = ∑ x ∈ (Finset.Icc 1 H ×ˢ Finset.Icc 1 H).filter (fun x => IsSquare (x.1 * x.2)),
      (2 * (H : ℤ) + 1 - 2 * (Nat.sqrt (x.1 * x.2) : ℤ)) := by
  sorry

end AfifurrahmanWicaksono2026
