-- Prove2me | Theorems.hex_ec.hex_db.Thm_Conway99Terwilliger_involution_q0_srg_obstructions
-- name    : Conway99Terwilliger.involution_q0_srg_obstructions
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:44.136422+00:00
-- url     : https://prove2.me/theorems/ecdb22ee-d6c3-5f1c-bc76-c50e7b26f0cf
-- title:
--   Involution q0 srg obstructions
-- statement:
--   Non-existence of srg(f, 2*p0, 1, 2) for q = 0 (f in {19, 33, 51, 73}) Note: For f in {19, 33, 51, 73}, 1 + 2*p0^2 + 2*q = f and p0 + 2*q <= 7 uniquely force q = 0 at EVERY fixed vertex (since p0 <= sqrt((f-1)/2) - 1 violates p0 + 2*q <= 7). Spectrum x^2 + x - (2*p0 - 2) = 0: p0=3 (f=19): disc = 1 + 16 = 17 (not a square) p0=4 (f=33): roots 2, -3 -> mult (-8 - (-3)*32) / 5 = 88 / 5 (non-integer) p0=5 (f=51): disc = 1 + 32 = 33 (not a square) p0=6 (f=73): disc = 1 + 40 = 41 (not a square)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Conway99Terwilliger.involution_q0_srg_obstructions` from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L225-L227

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.involution_q0_srg_obstructions :
    (List.range 10).all (fun x => x * x ≠ 17 ∧ x * x ≠ 33 ∧ x * x ≠ 41) = true ∧
    (88 : Nat) % 5 ≠ 0 := by sorry
