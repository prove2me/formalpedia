-- Prove2me | Theorems.hex_dc.hex_e8.Thm_ModPHammingCapacity_odd_cancel_two_mod
-- name    : ModPHammingCapacity.odd_cancel_two_mod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:14:07.776177+00:00
-- url     : https://prove2.me/theorems/dce86b5a-26e5-513d-8c4a-2d693da4e0b2
-- title:
--   Odd cancel two mod (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.odd_cancel_two_mod` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1331-L1363

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.odd_cancel_two_mod (p : Nat) (hp_odd : p % 2 = 1) (s : Int)
    (hanti : (s + s) % (p : Int) = 0) : s % (p : Int) = 0 := by sorry
