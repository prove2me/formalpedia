-- Prove2me | Theorems.hex_f1.hex_c4.Thm_ThresholdTwinSNFCore_split_dist_unique_singularity
-- name    : ThresholdTwinSNFCore.split_dist_unique_singularity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:39:22.568167+00:00
-- url     : https://prove2.me/theorems/f1c43130-22fd-5e1f-a316-b2aa9540da8a
-- title:
--   Split dist unique singularity: 15. Unique singularity classification for positive integers a, b:
-- statement:
--   15. Unique singularity classification for positive integers a, b:
--           (a - 2) * (b - 2) = 2  <->  (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ThresholdTwinSNFCore.split_dist_unique_singularity` from `src/lean/ThresholdTwinSNFCore.lean` (`ARR-2026-2H0G6RG2DR8KBTMY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Threshold Graphs and Modular Blowups Across Adjacency, Seidel, Distance, and Laplacian Matrices", AIRR.SCIENCE record ARR-2026-2H0G6RG2DR8KBTMY, https://airr.science/papers/ARR-2026-2H0G6RG2DR8KBTMY/ â€” src/lean/ThresholdTwinSNFCore.lean#L114-L137

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem ThresholdTwinSNFCore.split_dist_unique_singularity (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a : Int) - 2) * ((b : Int) - 2) = 2 ↔ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by sorry
