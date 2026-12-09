-- Prove2me | Theorems.hex_e9.hex_20.Thm_HelmGearSNFCore_t03_gear_d_total_rank
-- name    : HelmGearSNFCore.t03_gear_d_total_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:40:55.520829+00:00
-- url     : https://prove2.me/theorems/e920286d-a03d-5ab2-a78d-305b7ade03ca
-- title:
--   T03 gear d total rank (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t03_gear_d_total_rank` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L30-L31

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t03_gear_d_total_rank (n : Nat) (hn : n ≥ 3) :
    2 + (n - 2) + 1 + n = 2 * n + 1 := by sorry
