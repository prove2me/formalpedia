-- Prove2me | Theorems.hex_ea.hex_93.Thm_LatinSquareMOLSSNFCore_t09_n8_l3_counts
-- name    : LatinSquareMOLSSNFCore.t09_n8_l3_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:22.470298+00:00
-- url     : https://prove2.me/theorems/ea935bcb-36d0-5d56-b22a-ec7c10c5975b
-- title:
--   T09 n8 l3 counts (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t09_n8_l3_counts` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L86-L89

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t09_n8_l3_counts :
    distUnitExp 8 = 42 ∧ distMidExp 8 = 21 ∧ distTopFactor 8 = 105 ∧
    (18 + 1 + 2 + 22 + 2 + 2 + 16 + 1 : Nat) = 64 ∧
    (16 + 4 + 1 + 21 + 3 + 4 + 14 + 1 : Nat) = 64 := by sorry
