-- Prove2me | Theorems.hex_f7.hex_61.Thm_WignerMomentMagic_sumPow3_iabs_nonneg
-- name    : WignerMomentMagic.sumPow3_iabs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:49:40.158933+00:00
-- url     : https://prove2.me/theorems/f7616864-1e09-5e53-b449-ece7e1d93cab
-- title:
--   Sum Pow3 iabs nonneg (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.sumPow3_iabs_nonneg` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L538-L548

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.sumPow3_iabs_nonneg (xs : List Int) : 0 ≤ sumPow 3 (xs.map iabs) := by sorry
