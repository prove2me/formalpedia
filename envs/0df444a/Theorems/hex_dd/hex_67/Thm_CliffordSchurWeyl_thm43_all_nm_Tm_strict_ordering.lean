-- Prove2me | Theorems.hex_dd.hex_67.Thm_CliffordSchurWeyl_thm43_all_nm_Tm_strict_ordering
-- name    : CliffordSchurWeyl.thm43_all_nm_Tm_strict_ordering
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:29:42.617548+00:00
-- url     : https://prove2.me/theorems/dd679f24-45bb-544c-9536-e5453b4ddf6c
-- title:
--   Thm43 all nm Tm strict ordering: Theorem 43: Exact all-(n, m) strict ordering 0 < mu_(4)(T_m) < mu_(2,2)(T_m) < mu_(1^4)(T_m) <= 53/63 < 1
-- statement:
--   Theorem 43: Exact all-(n, m) strict ordering 0 < mu_(4)(T_m) < mu_(2,2)(T_m) < mu_(1^4)(T_m) <= 53/63 < 1
--       for all d = 2^n >= 8 and 1 <= m <= n (homogenized with a = (3/4)^m * Q, b = (1/2)^m * Q,
--       using 3*b <= 2*a and d*a >= 3*Q, d*b >= Q).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CliffordSchurWeyl.thm43_all_nm_Tm_strict_ordering` from `src/lean/CliffordSchurWeyl.lean` (`ARR-2026-5SAHXW64Q899ETTD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exceptional SU(4)/{+-I} ~= SO(6) Reduction, Sharp Three-Tier L4-Hadamard Obstructions, Exact All-n Clifford Schur-Weyl Two-Mode Commutator Decay, and the Univer", AIRR.SCIENCE record ARR-2026-5SAHXW64Q899ETTD, https://airr.science/papers/ARR-2026-5SAHXW64Q899ETTD/ — src/lean/CliffordSchurWeyl.lean#L1267-L1400

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem CliffordSchurWeyl.thm43_all_nm_Tm_strict_ordering (d a b Q : Int) (hd : 8 ≤ d) (hQ : 0 < Q)
    (hba : 3 * b ≤ 2 * a) (hda : 3 * Q ≤ d * a) (hdb : Q ≤ d * b) :
    (0 < (d + 3) * (d * d * (d * a) + 3 * (d * (d * b))) - 4 * (d + 1) * (d + 2) * Q) ∧
    (0 < 3 * (d * d * d) * (d + 2) * a - 3 * (d * d) * (d + 3) * (d - 2) * b - 12 * d * (d + 1) * Q) ∧
    (0 < 3 * (d * d * d) * (d - 2) * a - 3 * (d * d) * (d - 3) * (d + 2) * b - 12 * d * (d - 1) * Q) := by sorry
