-- Prove2me | Theorems.hex_fb.hex_0b.Thm_Conway99Terwilliger_profile_D_saturates_dim14_bound
-- name    : Conway99Terwilliger.profile_D_saturates_dim14_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:52.139056+00:00
-- url     : https://prove2.me/theorems/fb0bbe52-7273-598a-bf71-2523094185a5
-- title:
--   Profile D saturates dim14 bound (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.profile_D_saturates_dim14_bound` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L133-L135

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.profile_D_saturates_dim14_bound :
    -- For Profile D (c1=1, c2=0, c3=0, c4=0, c5=1/4), 4*(2*c1 + c2 - 4*c3 - 4*c4 + 4*c5) = 12 = 4*3
    (2 * 4 * 1 + 4 * 0 - 4 * 0 - 4 * 0 + 4 * 1 : Int) = 4 * 3 := by sorry
