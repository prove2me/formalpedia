-- Prove2me | Theorems.hex_de.hex_15.Thm_BinaryTrinomials_T13_strict_composite_thirteen_family
-- name    : BinaryTrinomials.T13_strict_composite_thirteen_family
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:11:48.997794+00:00
-- url     : https://prove2.me/theorems/de158f06-1016-54f7-bb3a-410d1790f042
-- title:
--   T13 strict composite thirteen family: T13: Strict compositeness for EVERY k = 6t+5 (t >= 0): M_{6t+5} > 13 and 13 | M_{6t+5}
-- statement:
--   T13: Strict compositeness for EVERY k = 6t+5 (t >= 0): M_{6t+5} > 13 and 13 | M_{6t+5}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T13_strict_composite_thirteen_family` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L196-L204

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T13_strict_composite_thirteen_family (t : Nat) :
    13 < M_mod (6 * t + 5) ∧ M_mod (6 * t + 5) % 13 = 0 := by sorry
