-- Prove2me | Theorems.hex_f4.hex_c2.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineMode_mulVec
-- name    : SquareMaximality.Rectangle.Spectral.rectangleCosineMode_mulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:31:43.181215+00:00
-- url     : https://prove2.me/theorems/f4c21337-e5af-535a-a33a-18098ba693e2
-- title:
--   Spectral: rectangle Cosine Mode mul Vec
-- statement:
--   The tensor cosine modes diagonalize the rectangular Laplacian.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L398-L410
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L398-L410

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable

theorem SquareMaximality.Rectangle.Spectral.rectangleCosineMode_mulVec {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (jk : Fin a × Fin t) :
    (pathGraph a □ pathGraph t).lapMatrix ℝ *ᵥ rectangleCosineMode a t jk =
      eigenvalue a t jk.1 jk.2 • rectangleCosineMode a t jk := by sorry
