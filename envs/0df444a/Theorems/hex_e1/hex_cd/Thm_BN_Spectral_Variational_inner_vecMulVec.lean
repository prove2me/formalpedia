-- Prove2me | Theorems.hex_e1.hex_cd.Thm_BN_Spectral_Variational_inner_vecMulVec
-- name    : BN.Spectral.Variational.inner_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:25.044334+00:00
-- url     : https://prove2.me/theorems/e1cd3755-db6e-42f6-95a3-7f122732478a
-- title:
--   Variational: inner vec Mul Vec
-- statement:
--   The Variational construction uses the inner vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L334-L346
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L334-L346

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.Spectral.Variational.inner_vecMulVec (C : Matrix n n ℝ) (u : n → ℝ) :
    inner C (vecMulVec u u) = u ⬝ᵥ C *ᵥ u := by sorry

alias «BN».«inner_vecMulVec» := BN.Spectral.Variational.inner_vecMulVec
