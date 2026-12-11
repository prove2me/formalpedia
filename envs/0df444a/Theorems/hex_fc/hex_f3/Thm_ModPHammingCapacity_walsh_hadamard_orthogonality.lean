-- Prove2me | Theorems.hex_fc.hex_f3.Thm_ModPHammingCapacity_walsh_hadamard_orthogonality
-- name    : ModPHammingCapacity.walsh_hadamard_orthogonality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:15:08.222233+00:00
-- url     : https://prove2.me/theorems/fcf3573d-9fe6-5b0b-b2d1-a231e525f183
-- title:
--   Walsh hadamard orthogonality: Theorem 10: Explicit Walsh-Hadamard Orthogonality over F_2^n (Theorem 3.1(1))
-- statement:
--   Theorem 10: Explicit Walsh-Hadamard Orthogonality over F_2^n (Theorem 3.1(1)).
--       For ALL n and ALL u, v : Fin n → Bool,
--         ∑_{x ∈ F_2^n} (-1)^{⟨u, x⟩} (-1)^{⟨v, x⟩} = if u = v then 2^n else 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ModPHammingCapacity.walsh_hadamard_orthogonality` from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1175-L1224

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.walsh_hadamard_orthogonality : ∀ (n : Nat) (u v : Fin n → Bool),
    sumBoolVec (fun x => walshSign u x * walshSign v x) =
      if u = v then ((2 ^ n : Nat) : Int) else 0 := by sorry
