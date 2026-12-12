-- Prove2me | Theorems.hex_ec.hex_4e.Thm_QuditBH_sumDiffSq_nonneg
-- name    : QuditBH.sumDiffSq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:59:12.660785+00:00
-- url     : https://prove2.me/theorems/ec4e30ab-6d1c-56bd-81ca-829d7526036f
-- title:
--   Sum Diff Sq nonneg (ARR-2026-6Q7ZC60VX78X0BP3)
-- statement:
--   Formalized theorem `QuditBH.sumDiffSq_nonneg` from **Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems** (`ARR-2026-6Q7ZC60VX78X0BP3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L197-L203

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.sumDiffSq_nonneg (x : Int) : ∀ (xs : List Int), 0 <= sumDiffSq x xs := by sorry
