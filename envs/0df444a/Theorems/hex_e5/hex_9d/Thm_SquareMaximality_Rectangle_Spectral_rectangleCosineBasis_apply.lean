-- Prove2me | Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
-- name    : SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:04:54.203334+00:00
-- url     : https://prove2.me/theorems/e59d0fe5-3577-54d6-b4c6-a72168dd5db5
-- title:
--   Spectral: rectangle Cosine Basis apply
-- statement:
--   The Spectral construction uses the rectangle Cosine Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L370-L375
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Spectral.lean#L370-L375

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

theorem SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (jk : Fin a × Fin t) :
    rectangleCosineBasis a t ha ht jk = rectangleCosineMode a t jk := by sorry
