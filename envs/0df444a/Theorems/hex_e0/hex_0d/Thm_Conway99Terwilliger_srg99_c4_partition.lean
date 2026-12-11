-- Prove2me | Theorems.hex_e0.hex_0d.Thm_Conway99Terwilliger_srg99_c4_partition
-- name    : Conway99Terwilliger.srg99_c4_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:04.321679+00:00
-- url     : https://prove2.me/theorems/e00dadcf-b222-580b-914d-7aa16a3a6848
-- title:
--   Srg99 c4 partition: ! ## Section 5: Exact C4, C5, and C6 Combinatorial Walk Identities
-- statement:
--   ! ## Section 5: Exact C4, C5, and C6 Combinatorial Walk Identities
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Conway99Terwilliger.srg99_c4_partition` from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L168-L170

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_c4_partition :
    (99 * 84 / 2 : Nat) = 4158 ∧ 4158 / 2 = 2079 ∧
    (84 + 84 + 840 + 1071 : Nat) = 2079 ∧ 693 * 12 / 4 = 2079 := by sorry
