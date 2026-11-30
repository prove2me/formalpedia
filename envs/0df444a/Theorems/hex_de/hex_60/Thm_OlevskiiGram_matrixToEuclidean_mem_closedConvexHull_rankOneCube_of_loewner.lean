-- Prove2me | Theorems.hex_de.hex_60.Thm_OlevskiiGram_matrixToEuclidean_mem_closedConvexHull_rankOneCube_of_loewner
-- name    : OlevskiiGram.matrixToEuclidean_mem_closedConvexHull_rankOneCube_of_loewner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:26:05.393256+00:00
-- url     : https://prove2.me/theorems/de60197b-79cc-551c-addd-2a62bbb4c0de
-- title:
--   Olevskii Gram: matrix To Euclidean mem closed Convex Hull rank One Cube of loewner
-- statement:
--   Ball--Prodromou and separation put every real symmetric `0 ≤ T ≤ I` into the
--   closed convex hull of flattened rank-one cube matrices.
--
--   The remaining step toward `HasRealConvexDecomposition` is to replace this
--   closed-hull membership by ordinary convex-hull membership for the compact
--   rank-one cube image.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1683-L1738
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/BallProdromou.lean#L1683-L1738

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

theorem OlevskiiGram.matrixToEuclidean_mem_closedConvexHull_rankOneCube_of_loewner
    {d : Type*} [Fintype d] [DecidableEq d]
    (T : Matrix d d ℝ) (hT : RealSymmetric T)
    (hTbetween : RealLoewnerBetweenZeroAndOne T) :
    matrixToEuclidean T ∈
      closedConvexHull ℝ (realRankOneCubeEuclideanSet d) := by sorry
