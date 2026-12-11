-- Prove2me | Theorems.hex_ff.hex_bf.Thm_ModPHammingCapacity_barLambdaMinAux_mem
-- name    : ModPHammingCapacity.barLambdaMinAux_mem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:14:44.774796+00:00
-- url     : https://prove2.me/theorems/ffbfeada-5ade-5fa0-8a4b-84e1c23112fe
-- title:
--   Bar Lambda Min Aux mem (ARR-2026-2DSFKCFZKS9KYBYH)
-- statement:
--   Formalized theorem `ModPHammingCapacity.barLambdaMinAux_mem` from **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1559-L1576

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.barLambdaMinAux_mem (n : Nat) :
    ∀ m : Nat, 1 ≤ m → ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧ barLambdaMinAux n m = barLambdaP3 n k := by sorry
