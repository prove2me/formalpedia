-- Prove2me | Theorems.hex_fa.hex_c9.Thm_AllKCycleCompleteSNFCore_coprime_k_succ_mul
-- name    : AllKCycleCompleteSNFCore.coprime_k_succ_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:52:07.007761+00:00
-- url     : https://prove2.me/theorems/fac92855-5116-5f74-94ed-b81121ac4958
-- title:
--   Coprime k succ mul (ARR-2026-1FMK91QSZQ8QASAT)
-- statement:
--   Formalized theorem `AllKCycleCompleteSNFCore.coprime_k_succ_mul` from **Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual Bezout Ramps** (`ARR-2026-1FMK91QSZQ8QASAT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AllKCycleCompleteSNFCore.lean` (`ARR-2026-1FMK91QSZQ8QASAT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Smith Normal Form and Integral Cokernel Classification of All k-Cycle Power Distance Matrices D(C_n^k) via Schur-Complement Kernel Saturation and Dual ", AIRR.SCIENCE record ARR-2026-1FMK91QSZQ8QASAT, https://airr.science/papers/ARR-2026-1FMK91QSZQ8QASAT/ â€” src/lean/AllKCycleCompleteSNFCore.lean#L30-L37

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem AllKCycleCompleteSNFCore.coprime_k_succ_mul (k m : Nat) : Nat.gcd k (m * k + 1) = 1 := by sorry
