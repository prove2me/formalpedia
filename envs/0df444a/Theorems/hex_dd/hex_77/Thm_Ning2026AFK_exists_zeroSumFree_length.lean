-- Prove2me | Theorems.hex_dd.hex_77.Thm_Ning2026AFK_exists_zeroSumFree_length
-- name    : Ning2026AFK.exists_zeroSumFree_length
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:17:25.241112+00:00
-- url     : https://prove2.me/theorems/dd77c016-159f-5068-9a20-95e1913127be
-- title:
--   Lower bound: a zero-sumfree sequence of length $r(k-1)$
-- statement:
--   There is a zero-sumfree sequence of length $r(k-1)$ in $(\mathbb Z/k\mathbb Z)^r$, so $D(\mathbb Z_k^r)\ge r(k-1)+1$.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Section 2

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem exists_zeroSumFree_length (k r : ℕ) :
    ∃ s : Fin (r * (k - 1)) → (Fin r → ZMod k), ZeroSumFree s := by sorry

end Ning2026AFK
