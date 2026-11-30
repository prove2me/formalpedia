-- Prove2me | Theorems.hex_fc.hex_14.Thm_OlevskiiGram_bpPhi_maximizer_comparison_dropLast_sum
-- name    : OlevskiiGram.bpPhi_maximizer_comparison_dropLast_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:06:10.781237+00:00
-- url     : https://prove2.me/theorems/fc14a467-f082-57d8-bac2-a384e68287d7
-- title:
--   Olevskii Gram: bp Phi maximizer comparison drop Last sum
-- statement:
--   The same comparison in explicit coordinate-sum form:
--   `∑_{i<m} (s_i-s_m) wPrev_i^2 ≤ ∑_{i<m} (s_i-s_m) wCur_i^2`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L409-L423
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L409-L423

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

theorem OlevskiiGram.bpPhi_maximizer_comparison_dropLast_sum
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) (s : ℕ → ℝ)
    {wCur : Fin (m + 1) → ℝ} {wPrev : Fin m → ℝ}
    (hmax : ∀ y : Fin (m + 1) → ℝ, y ∈ constraintPolytope u →
      weightedSquareSum (bpPhiWeights s m) y ≤
        weightedSquareSum (bpPhiWeights s m) wCur)
    (hPrev : wPrev ∈ constraintPolytope (dropLastConstraints u)) :
    (∑ i : Fin m, (s i - s m) * wPrev i ^ 2) ≤
      ∑ i : Fin m, (s i - s m) * wCur i.castSucc ^ 2 := by sorry
