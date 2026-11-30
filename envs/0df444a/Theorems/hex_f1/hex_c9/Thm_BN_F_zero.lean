-- Prove2me | Theorems.hex_f1.hex_c9.Thm_BN_F_zero
-- name    : BN.F_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:40.540013+00:00
-- url     : https://prove2.me/theorems/f1c9c22e-848e-56d8-abfb-1959a2d97598
-- title:
--   BN: F zero
-- statement:
--   The BN construction uses the F zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L66-L74
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L66-L74

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.F_zero : F (A := (0 : Matrix n n ℝ)) isHermitian_zero = 0 := by sorry
