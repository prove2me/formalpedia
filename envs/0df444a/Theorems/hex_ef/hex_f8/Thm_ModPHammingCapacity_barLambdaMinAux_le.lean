-- Prove2me | Theorems.hex_ef.hex_f8.Thm_ModPHammingCapacity_barLambdaMinAux_le
-- name    : ModPHammingCapacity.barLambdaMinAux_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:14:38.375941+00:00
-- url     : https://prove2.me/theorems/eff88284-59c6-58a9-ad4e-ad35ce376dcd
-- title:
--   Bar Lambda Min Aux le (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.barLambdaMinAux_le` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1538-L1557

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.barLambdaMinAux_le (n : Nat) :
    ∀ m k : Nat, 1 ≤ k → k ≤ m → barLambdaMinAux n m ≤ barLambdaP3 n k := by sorry
