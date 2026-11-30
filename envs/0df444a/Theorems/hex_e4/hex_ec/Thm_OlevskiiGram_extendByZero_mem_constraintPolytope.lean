-- Prove2me | Theorems.hex_e4.hex_ec.Thm_OlevskiiGram_extendByZero_mem_constraintPolytope
-- name    : OlevskiiGram.extendByZero_mem_constraintPolytope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:05:49.895888+00:00
-- url     : https://prove2.me/theorems/e4ec8161-cf93-5b11-8acf-5de566ccc367
-- title:
--   Olevskii Gram: extend By Zero mem constraint Polytope
-- statement:
--   The TeX inclusion `C_{m-1} ⊆ C_m`: a feasible point for the truncated
--   constraints remains feasible after adding a zero last coordinate.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L381-L387
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L381-L387

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram

theorem OlevskiiGram.extendByZero_mem_constraintPolytope
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) {x : Fin m → ℝ}
    (hx : x ∈ constraintPolytope (dropLastConstraints u)) :
    extendByZero x ∈ constraintPolytope u := by sorry
