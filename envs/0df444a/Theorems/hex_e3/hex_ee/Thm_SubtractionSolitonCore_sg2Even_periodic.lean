-- Prove2me | Theorems.hex_e3.hex_ee.Thm_SubtractionSolitonCore_sg2Even_periodic
-- name    : SubtractionSolitonCore.sg2Even_periodic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:02.047129+00:00
-- url     : https://prove2.me/theorems/e3ee0831-1065-5a38-b2f7-0ef267d0eb3d
-- title:
--   Sg2 Even periodic: Theorem 4 (Exact Periodicity of `sg2Even`):
-- statement:
--   Theorem 4 (Exact Periodicity of `sg2Even`):
--       `sg2Even k (n + (2k + 1)) = sg2Even k n` for all `k, n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.sg2Even_periodic` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L85-L90

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.sg2Even_periodic (k n : Nat) :
    sg2Even k (n + (2 * k + 1)) = sg2Even k n := by sorry
