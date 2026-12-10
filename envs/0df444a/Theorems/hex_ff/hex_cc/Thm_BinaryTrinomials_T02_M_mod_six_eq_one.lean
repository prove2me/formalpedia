-- Prove2me | Theorems.hex_ff.hex_cc.Thm_BinaryTrinomials_T02_M_mod_six_eq_one
-- name    : BinaryTrinomials.T02_M_mod_six_eq_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:10:01.648181+00:00
-- url     : https://prove2.me/theorems/ffccf9e2-aab9-50ea-b07d-083eeb6f1498
-- title:
--   T02 M mod six eq one: T02: Universal congruence M_k ≡ 1 (mod 6) for all k >= 1
-- statement:
--   T02: Universal congruence M_k ≡ 1 (mod 6) for all k >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BinaryTrinomials.T02_M_mod_six_eq_one` from `src/lean/BinaryTrinomialsCert.lean` (`ARR-2026-19HWH5MKYH8PBBTY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean#L40-L47

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem BinaryTrinomials.T02_M_mod_six_eq_one (k : Nat) (hk : 1 ≤ k) : M_mod k % 6 = 1 := by sorry
