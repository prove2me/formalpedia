-- Prove2me | Theorems.hex_f8.hex_f0.Thm_BN_laplacianCoeff_eq_min
-- name    : BN.laplacianCoeff_eq_min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:45:25.783124+00:00
-- url     : https://prove2.me/theorems/f8f09394-7e04-499c-834b-d5e40db539c4
-- title:
--   BN: laplacian Coeff eq min
-- statement:
--   The BN construction uses the laplacian Coeff eq min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L215-L218
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L215-L218

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [Fintype n] [DecidableEq n]

theorem BN.laplacianCoeff_eq_min (X : Matrix n n ℝ) (i j : n) :
    laplacianCoeff X i j = if i < j then (min (X i j) 0) ^ 2 else 0 := by sorry
