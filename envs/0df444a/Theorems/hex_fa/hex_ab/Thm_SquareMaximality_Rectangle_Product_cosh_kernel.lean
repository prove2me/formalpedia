-- Prove2me | Theorems.hex_fa.hex_ab.Thm_SquareMaximality_Rectangle_Product_cosh_kernel
-- name    : SquareMaximality.Rectangle.Product.cosh_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:01:46.746972+00:00
-- url     : https://prove2.me/theorems/faabb480-ad98-5aa6-9626-1a024762aac4
-- title:
--   Product: cosh kernel
-- statement:
--   The Product construction uses the cosh kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L94-L98
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L94-L98

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.cosh_kernel (x : ℝ) :
    Real.cosh (kernel x) = 2 - Real.cos (Real.pi * x) := by sorry
