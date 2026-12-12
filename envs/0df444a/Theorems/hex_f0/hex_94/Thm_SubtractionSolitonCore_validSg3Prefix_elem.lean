-- Prove2me | Theorems.hex_f0.hex_94.Thm_SubtractionSolitonCore_validSg3Prefix_elem
-- name    : SubtractionSolitonCore.validSg3Prefix_elem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:24.816927+00:00
-- url     : https://prove2.me/theorems/f09420fc-2f9f-58ff-82f2-e2fb2b711c50
-- title:
--   Valid Sg3 Prefix elem (ARR-2026-3BW0CKW16W9KNB78)
-- statement:
--   Formalized theorem `SubtractionSolitonCore.validSg3Prefix_elem` from **Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games** (`ARR-2026-3BW0CKW16W9KNB78`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L564-L578

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.validSg3Prefix_elem (b c : Nat) (tab : List Nat) (M : Nat)
    (h : validSg3Prefix b c tab M = true) :
    ∀ n, n < M → validSg3Entry b c tab n = true := by sorry
