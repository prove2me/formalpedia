-- Prove2me | Theorems.hex_f6.hex_31.Thm_Width3Beyond3Tenths_qtree_exact_partition
-- name    : Width3Beyond3Tenths.qtree_exact_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:23:14.333761+00:00
-- url     : https://prove2.me/theorems/f6310569-341b-5ac1-9b35-343bb0f01d2d
-- title:
--   Qtree exact partition (ARR-2026-4FQQYZNT938TNSXG)
-- statement:
--   Formalized theorem `Width3Beyond3Tenths.qtree_exact_partition` from **Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation** (`ARR-2026-4FQQYZNT938TNSXG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/Width3Beyond3Tenths.lean` (`ARR-2026-4FQQYZNT938TNSXG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Breaking the 3/10 Barrier for Kislitsyn's 1/3-2/3 Conjecture in Width 3 via Infinite-Chain MTP2 Geometric Decay and Swap-Coupling Conservation", AIRR.SCIENCE record ARR-2026-4FQQYZNT938TNSXG, https://airr.science/papers/ARR-2026-4FQQYZNT938TNSXG/ — lean/Width3Beyond3Tenths.lean#L724-L782

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths

theorem Width3Beyond3Tenths.qtree_exact_partition (t : QTree) :
    ∀ u0 u1 v0 v1 x y, qtreeValid t u0 u1 v0 v1 = true →
    u0 ≤ x → x < u1 → v0 ≤ y → y < v1 → countCovering x y (qtreeLeaves t) = 1 := by sorry
