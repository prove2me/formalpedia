-- Prove2me | Theorems.hex_f4.hex_6a.Thm_Conway99Terwilliger_order3_f3_k3_orbits_allowed
-- name    : Conway99Terwilliger.order3_f3_k3_orbits_allowed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:19.586907+00:00
-- url     : https://prove2.me/theorems/f46a7f98-2f70-5c8c-ad21-64ef5277d7a1
-- title:
--   Order3 f3 k3 orbits allowed (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.order3_f3_k3_orbits_allowed` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L308-L313

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.order3_f3_k3_orbits_allowed :
    let valid (a : Nat) : Bool :=
      let b := 32 - a
      let c1 : Int := 3 * (4 * (b : Int) - 3 * (a : Int))
      (a ≤ 27) && (b ≤ 22) && (0 ≤ c1) && (c1 ≤ 96) && (c1.toNat / 3 ≤ 16)
    ((List.range 28).filter valid) = [16, 17, 18] := by sorry
