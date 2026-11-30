-- Prove2me | Theorems.hex_f7.hex_12.Thm_OlevskiiGram_bp_induction_step
-- name    : OlevskiiGram.bp_induction_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:46:47.695451+00:00
-- url     : https://prove2.me/theorems/f71268e8-9883-5510-829e-cb9d5881f20d
-- title:
--   Olevskii Gram: bp induction step
-- statement:
--   One numerical step in the Ball--Prodromou induction.
--
--   The hypotheses correspond exactly to the TeX proof:
--   * the maximizer comparison for `Φ_m`;
--   * the induction hypothesis at level `m`;
--   * the norm-lower estimate for the current maximizer;
--   * nonnegativity of the spectral gap `s_m - s_{m+1}`.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L533-L549
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L533-L549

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

theorem OlevskiiGram.bp_induction_step
    (s xPrev xCur : ℕ → ℝ) (m : ℕ)
    (hmax :
      (∑ i ∈ Finset.range m, (s i - s m) * xCur i ^ 2) ≥
        ∑ i ∈ Finset.range m, (s i - s m) * xPrev i ^ 2)
    (hprev :
      (∑ i ∈ Finset.range m, (s i - s m) * xPrev i ^ 2) ≥
        ∑ i ∈ Finset.range m, (s i - s m))
    (hnorm :
      (m + 1 : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), xCur i ^ 2)
    (hgap : 0 ≤ s m - s (m + 1)) :
    (∑ i ∈ Finset.range (m + 1), (s i - s (m + 1)) * xCur i ^ 2) ≥
      ∑ i ∈ Finset.range (m + 1), (s i - s (m + 1)) := by sorry
