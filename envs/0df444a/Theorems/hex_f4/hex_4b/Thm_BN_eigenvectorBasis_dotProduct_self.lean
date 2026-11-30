-- Prove2me | Theorems.hex_f4.hex_4b.Thm_BN_eigenvectorBasis_dotProduct_self
-- name    : BN.eigenvectorBasis_dotProduct_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:44.273816+00:00
-- url     : https://prove2.me/theorems/f44b17a8-a3ea-5708-aeba-31ea71a28546
-- title:
--   BN: eigenvector Basis dot Product self
-- statement:
--   The BN construction uses the eigenvector Basis dot Product self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L35-L40
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L35-L40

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

theorem BN.eigenvectorBasis_dotProduct_self (hB : B.IsHermitian) (i : n) :
    (hB.eigenvectorBasis i : n → ℝ) ⬝ᵥ (hB.eigenvectorBasis i : n → ℝ) = 1 := by sorry
