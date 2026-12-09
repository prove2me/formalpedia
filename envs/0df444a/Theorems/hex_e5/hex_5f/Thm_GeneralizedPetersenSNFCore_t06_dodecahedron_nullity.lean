-- Prove2me | Theorems.hex_e5.hex_5f.Thm_GeneralizedPetersenSNFCore_t06_dodecahedron_nullity
-- name    : GeneralizedPetersenSNFCore.t06_dodecahedron_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:59:43.685829+00:00
-- url     : https://prove2.me/theorems/e55f0083-bf3d-522d-b5bb-066e4704f784
-- title:
--   T06 dodecahedron nullity (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t06_dodecahedron_nullity` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L51-L53

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t06_dodecahedron_nullity :
    nullityGP2A 10 = 4 ∧ gp2RankA 10 = 16 := by sorry
