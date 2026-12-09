-- Prove2me | Theorems.hex_f2.hex_40.Thm_GeneralizedPetersenSNFCore_t16_gp3_signless_root_neg1
-- name    : GeneralizedPetersenSNFCore.t16_gp3_signless_root_neg1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:00:54.458482+00:00
-- url     : https://prove2.me/theorems/f2407c5f-1c28-59ea-ad75-30558d485ec5
-- title:
--   T16 gp3 signless root neg1 (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t16_gp3_signless_root_neg1` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L96-L99

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t16_gp3_signless_root_neg1 :
    (-1)^8 - 3*(-1)^7 + (-1)^6 - 3*(-1)^5 + 8*(-1)^4 - 3*(-1)^3 + (-1)^2 - 3*(-1) + 1 = 24 ∧
    (-1)^8 + 3*(-1)^7 + (-1)^6 + 3*(-1)^5 + 8*(-1)^4 + 3*(-1)^3 + (-1)^2 + 3*(-1) + 1 = 0 := by sorry
