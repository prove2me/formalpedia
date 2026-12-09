-- Prove2me | Theorems.hex_f4.hex_0b.Thm_CirculantCompanionCore_double_length_dim
-- name    : CirculantCompanionCore.double_length_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:35:22.482472+00:00
-- url     : https://prove2.me/theorems/f40b2b52-59c6-5466-a44c-8710d74858f4
-- title:
--   Double length dim: 4. Double-length splitting dimension balance: n + n = 2*n
-- statement:
--   4. Double-length splitting dimension balance: n + n = 2*n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.double_length_dim` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L43-L46

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.double_length_dim (n : Nat) :
    n + n = 2 * n := by sorry
