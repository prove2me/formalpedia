-- Prove2me | Theorems.hex_f9.hex_61.Thm_ManjiJung2026RS_count_total
-- name    : ManjiJung2026RS.count_total
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:07:11.506643+00:00
-- url     : https://prove2.me/theorems/f96185d4-92c0-5334-9373-edcb325f9a42
-- title:
--   The table sums to A(n)
-- statement:
--   For n >= 2, (K - 1 + [q∈Z]) + [q∈Z] + K + [n even] = A(n).
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Proof of Theorem 1, final count

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem count_total (n : ℕ) (hn : 2 ≤ n) :
    2 * K n - 1 + 2 * qInt n + (if Even n then 1 else 0) = (A n : ℤ) := by
  sorry

end ManjiJung2026RS
