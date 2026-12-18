-- Prove2me | Theorems.hex_e3.hex_fd.Thm_Han2026Stern_psi_mahler
-- name    : Han2026Stern.psi_mahler
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:19:04.726479+00:00
-- url     : https://prove2.me/theorems/e3fd24da-f0d3-5f2a-853f-91876b7243b1
-- title:
--   Equation (mahler): (1 + x + x^2) Psi(x) = 1 + x^3 Psi(x^2), in coefficient form
-- statement:
--   For every k, psi(k) + psi(k-1) + psi(k-2) (missing terms omitted) equals [k = 0] plus psi((k-3)/2) when k >= 3 and k - 3 is even.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Equation (mahler)

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem psi_mahler (k : ℕ) :
    psi k + (if 1 ≤ k then psi (k - 1) else 0) + (if 2 ≤ k then psi (k - 2) else 0) =
      (if k = 0 then 1 else 0) + (if 3 ≤ k ∧ (k - 3) % 2 = 0 then psi ((k - 3) / 2) else 0) := by
  sorry

end Han2026Stern
