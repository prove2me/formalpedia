-- Prove2me | Theorems.hex_e1.hex_ea.Thm_Conway99Terwilliger_srg99_eigen_roots
-- name    : Conway99Terwilliger.srg99_eigen_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:13:11.89794+00:00
-- url     : https://prove2.me/theorems/e1eab70d-d121-5656-99b6-3352158e424a
-- title:
--   Srg99 eigen roots (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.srg99_eigen_roots` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L17-L18

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_eigen_roots :
    (3 : Int) * 3 + 3 - 12 = 0 ∧ (-4 : Int) * (-4) + (-4) - 12 = 0 := by sorry
