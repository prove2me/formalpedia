-- Prove2me | Theorems.hex_e2.hex_c3.Thm_ConstOverheadCompile_Main_Supplement_taylor_register_cost
-- name    : ConstOverheadCompile.Main.Supplement.taylor_register_cost
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:23:29.580796+00:00
-- url     : https://prove2.me/theorems/e2c3b31b-6886-5a3e-aa8d-5c90dde12807
-- title:
--   Linear cost of Taylor order and binary register width
-- statement:
--   For every positive real c, the Taylor cutoff K(c,n) is positive and K times the binary width of K is O(n), uniformly over positive integers n.
-- source:
--   Supporting theorem for Lemma 12 of Quantum circuit compilation with constant overhead, STOC 2027 submission #397, Appendix C.2.

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient

namespace ConstOverheadCompile.Main.Supplement
theorem taylor_register_cost : ∀ c : ℝ, 0 < c → ∃ D : ℝ, 0 < D ∧
    ∀ n : ℕ, 1 ≤ n →
      1 ≤ taylorK c n ∧ ((taylorK c n : ℝ) * (kWidth (taylorK c n) : ℝ)) ≤ D * n := by sorry
end ConstOverheadCompile.Main.Supplement
