-- Prove2me | Theorems.hex_e5.hex_13.Thm_BN_SpectralSlice_F_le_turanFactor_mul_inner
-- name    : BN.SpectralSlice.F_le_turanFactor_mul_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:51:15.948534+00:00
-- url     : https://prove2.me/theorems/e5131711-5a7f-5bac-8356-bb6633f8bcbf
-- title:
--   Spectral Slice: F le turan Factor mul inner
-- statement:
--   **SP11.** Combining the support bound, Cauchy–Schwarz, and SP08.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L524-L591
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Weighted.lean#L524-L591

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
set_option autoImplicit true
open BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
variable [Nontrivial n]
open BN.SpectralSlice
variable {hB : B.IsHermitian} {hnn : ∀ i j, 0 ≤ B i j}
variable (s : SpectralSlice hB hnn)
variable {G : SimpleGraph n} [DecidableRel G.Adj]
include s hnn

theorem BN.SpectralSlice.F_le_turanFactor_mul_inner
    (hdiag : ∀ i, B i i = 0)
    (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0) :
    F hB ≤ turanFactor G * inner B B := by sorry
