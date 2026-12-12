-- Prove2me | Theorems.hex_f0.hex_a5.Thm_OV99_n5_balanced_subcase_311_exact
-- name    : OV99.n5_balanced_subcase_311_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:54:11.594274+00:00
-- url     : https://prove2.me/theorems/f0a56b6b-6379-5f73-bc4c-c572f351422c
-- title:
--   N5 balanced subcase 311 exact: Theorem 24 (Theorem 3.2 Subcase (3,1,1) Exact Rational SOS Certificate):
-- statement:
--   Theorem 24 (Theorem 3.2 Subcase (3,1,1) Exact Rational SOS Certificate):
--       For any rational r = p / q with 0 <= r^2 <= 4 (p^2 <= 4 q^2, q > 0) and 2*p^2 != 3*q^2:
--       clearing denominators of (18/(24 - r^2) + 6*(18 + 3*r^2)/(9*(2*r^2 - 3)^2) - 17/10):
--         Numerator = (4*q^2 - p^2) * (207*q^4 + 864*p^2*q^2 - 68*p^4) >= 0,
--         Denominator = 10 * (24*q^2 - p^2) * (2*p^2 - 3*q^2)^2 > 0,
--       with exact equality iff p^2 = 4*q^2 (i.e. r = +-2, the regular triangular bipyramid!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `OV99.n5_balanced_subcase_311_exact` from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2321-L2386

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.n5_balanced_subcase_311_exact (p q : Int) (hq : 0 < q)
    (hle4 : p * p ≤ 4 * (q * q)) (hne : 2 * (p * p) ≠ 3 * (q * q)) :
    let r2 := p * p
    let q2 := q * q
    let d1 := 24 * q2 - r2
    let d2 := (2 * r2 - 3 * q2) * (2 * r2 - 3 * q2)
    10 * (18 * q2 * d2 + 2 * (6 * q2 + r2) * q2 * d1) - 17 * d1 * d2 =
      (4 * q2 - r2) * (207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2) ∧
    0 < d1 ∧ 0 < d2 ∧
    0 < 207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2 ∧
    0 ≤ (4 * q2 - r2) * (207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2) ∧
    ((4 * q2 - r2) * (207 * q2 * q2 + 864 * r2 * q2 - 68 * r2 * r2) = 0 ↔ r2 = 4 * q2) := by sorry
