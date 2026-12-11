-- Prove2me | Theorems.hex_e1.hex_60.Thm_Conway99Terwilliger_srg99_edge_balance
-- name    : Conway99Terwilliger.srg99_edge_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:12:59.945466+00:00
-- url     : https://prove2.me/theorems/e1605f41-2b0e-5bef-8fb2-a7be1d7801f4
-- title:
--   Srg99 edge balance: ! ## Section 1: SRG(99, 14, 1, 2) Parameters, Spectrum, and Krein Exactness
-- statement:
--   ! ## Section 1: SRG(99, 14, 1, 2) Parameters, Spectrum, and Krein Exactness
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Conway99Terwilliger.srg99_edge_balance` from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L14-L15

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.srg99_edge_balance :
    14 * (14 - 1 - 1) = 2 * (99 - 14 - 1) := by sorry
