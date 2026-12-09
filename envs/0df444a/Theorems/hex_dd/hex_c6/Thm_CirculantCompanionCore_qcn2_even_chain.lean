-- Prove2me | Theorems.hex_dd.hex_c6.Thm_CirculantCompanionCore_qcn2_even_chain
-- name    : CirculantCompanionCore.qcn2_even_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:12.100426+00:00
-- url     : https://prove2.me/theorems/ddc65979-f5d5-5e34-ad17-9b739525cfc8
-- title:
--   Qcn2 even chain: 18. 2-adic chain for Q(C_n^2) even branch (n = 2,4 mod 6): 2^e | 2^(e+3)
-- statement:
--   18. 2-adic chain for Q(C_n^2) even branch (n = 2,4 mod 6): 2^e | 2^(e+3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.qcn2_even_chain` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L173-L177

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.qcn2_even_chain (e : Nat) :
    2 ^ e ∣ 2 ^ (e + 3) := by sorry
