-- Prove2me | Theorems.hex_ec.hex_8a.Thm_CirculantCompanionCore_even_reversal_dim
-- name    : CirculantCompanionCore.even_reversal_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:35:14.433051+00:00
-- url     : https://prove2.me/theorems/ec8a1204-b4cf-5ec9-9178-97b9b3df957f
-- title:
--   Even reversal dim: 3. Even reversal splitting dimension balance: 1 + 1 + (m - 1) + (m - 1) = 2*m
-- statement:
--   3. Even reversal splitting dimension balance: 1 + 1 + (m - 1) + (m - 1) = 2*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.even_reversal_dim` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L38-L41

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.even_reversal_dim (m : Nat) (hm : 1 ≤ m) :
    1 + 1 + (m - 1) + (m - 1) = 2 * m := by sorry
