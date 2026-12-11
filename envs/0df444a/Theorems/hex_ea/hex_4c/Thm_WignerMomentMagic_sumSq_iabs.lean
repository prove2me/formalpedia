-- Prove2me | Theorems.hex_ea.hex_4c.Thm_WignerMomentMagic_sumSq_iabs
-- name    : WignerMomentMagic.sumSq_iabs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:47:46.57167+00:00
-- url     : https://prove2.me/theorems/ea4c5063-80e5-5c68-8a58-f3c1a88815bd
-- title:
--   Sum Sq iabs (ARR-2026-5CA40C20968DTR6V)
-- statement:
--   Formalized theorem `WignerMomentMagic.sumSq_iabs` from **Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana** (`ARR-2026-5CA40C20968DTR6V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WignerMomentMagicCert.lean` (`ARR-2026-5CA40C20968DTR6V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Higher-Order Hankel-SOS Magic Lower Bounds, Infinite-Family Odd-Dimension Blind-Spot Separation, and Reverse-Monotonicity of Even-Moment Mana", AIRR.SCIENCE record ARR-2026-5CA40C20968DTR6V, https://airr.science/papers/ARR-2026-5CA40C20968DTR6V/ (DOI: 10.5281/zenodo.24642266) — src/lean/WignerMomentMagicCert.lean#L513-L520

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem WignerMomentMagic.sumSq_iabs (xs : List Int) : sumSq (xs.map iabs) = sumPow 2 xs := by sorry
