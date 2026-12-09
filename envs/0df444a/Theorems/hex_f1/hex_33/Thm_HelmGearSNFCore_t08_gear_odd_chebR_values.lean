-- Prove2me | Theorems.hex_f1.hex_33.Thm_HelmGearSNFCore_t08_gear_odd_chebR_values
-- name    : HelmGearSNFCore.t08_gear_odd_chebR_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:41:40.330163+00:00
-- url     : https://prove2.me/theorems/f1331cdd-4b91-5913-8c7c-f66bee534dea
-- title:
--   T08 gear odd cheb R values (ARR-2026-4FXFTTSA2Q85MSNT)
-- statement:
--   Formalized theorem `HelmGearSNFCore.t08_gear_odd_chebR_values` from **Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Collapse** (`ARR-2026-4FXFTTSA2Q85MSNT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HelmGearSNFCore.lean` (`ARR-2026-4FXFTTSA2Q85MSNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Helm H_n and Gear G_n Graphs: Pendant Wheel Inheritance, Chebyshev Subdivision Duality, and Half-Rank Distance Coll", AIRR.SCIENCE record ARR-2026-4FXFTTSA2Q85MSNT, https://airr.science/papers/ARR-2026-4FXFTTSA2Q85MSNT/ (DOI: 10.5281/zenodo.24967527) — src/lean/HelmGearSNFCore.lean#L45-L46

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem HelmGearSNFCore.t08_gear_odd_chebR_values :
    chebR 1 = 5 ∧ chebR 2 = 19 ∧ chebR 3 = 71 ∧ chebR 4 = 265 := by sorry
