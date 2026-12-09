-- Prove2me | Theorems.hex_f0.hex_70.Thm_CirculantCompanionCore_qcn2_mod6_chain2
-- name    : CirculantCompanionCore.qcn2_mod6_chain2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:36:24.310151+00:00
-- url     : https://prove2.me/theorems/f070c2e4-2196-5e51-ae6b-6e69a122704b
-- title:
--   Qcn2 mod6 chain2: 20. 2-adic chain for Q(C_n^2) mult-6 branch step 2: 2^(e+2) | 2^(e+3)
-- statement:
--   20. 2-adic chain for Q(C_n^2) mult-6 branch step 2: 2^(e+2) | 2^(e+3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CirculantCompanionCore.qcn2_mod6_chain2` from `src/lean/CirculantCompanionSNFCore.lean` (`ARR-2026-1V76912RSB8K59M6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Companion-Matrix Ring Duality for Periodic and Anti-Periodic Monic Circulants: Palindromic Odd-Prime Pairing, Complete Modulo-6 Lucas Classification o", AIRR.SCIENCE record ARR-2026-1V76912RSB8K59M6, https://airr.science/papers/ARR-2026-1V76912RSB8K59M6/ â€” src/lean/CirculantCompanionSNFCore.lean#L185-L190

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem CirculantCompanionCore.qcn2_mod6_chain2 (e : Nat) :
    2 ^ (e + 2) ∣ 2 ^ (e + 3) := by sorry
