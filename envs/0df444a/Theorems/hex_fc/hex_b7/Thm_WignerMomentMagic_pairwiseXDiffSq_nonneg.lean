-- Prove2me | Theorems.hex_fc.hex_b7.Thm_WignerMomentMagic_pairwiseXDiffSq_nonneg
-- name    : WignerMomentMagic.pairwiseXDiffSq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:49:21.786399+00:00
-- url     : https://prove2.me/theorems/fcb7b5f9-0eea-59a6-ac79-7d89a33602eb
-- title:
--   Pairwise XDiff Sq nonneg (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.pairwiseXDiffSq_nonneg` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L326-L335

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.pairwiseXDiffSq_nonneg (y : Int) (hy : 0 ≤ y) (xs : List Int) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ pairwiseXDiffSq y xs := by sorry
