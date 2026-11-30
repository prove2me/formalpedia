-- Prove2me | Theorems.hex_e6.hex_29.Thm_BN_dotProduct_mulVec_le_lambdaSecond_of_orthogonal
-- name    : BN.dotProduct_mulVec_le_lambdaSecond_of_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:47.710546+00:00
-- url     : https://prove2.me/theorems/e62948e3-4f5f-4c83-9f0e-09aa08aef014
-- title:
--   BN: dot Product mul Vec le lambda Second of orthogonal
-- statement:
--   On the orthogonal complement of a top eigenvector, the Rayleigh form is at
--   most `lambdaSecond`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L104-L156
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L104-L156

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.dotProduct_mulVec_le_lambdaSecond_of_orthogonal (hA : A.IsHermitian)
    [Nontrivial n] {x : n → ℝ} (hx : ∑ k, x k ^ 2 = 1)
    (horth :
      euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
          ⟨0, Fintype.card_pos⟩)
        (toLp 2 x) = 0) :
    x ⬝ᵥ A *ᵥ x ≤ lambdaSecond hA := by sorry
