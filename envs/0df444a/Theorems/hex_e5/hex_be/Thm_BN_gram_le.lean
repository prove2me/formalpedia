-- Prove2me | Theorems.hex_e5.hex_be.Thm_BN_gram_le
-- name    : BN.gram_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:40:17.697198+00:00
-- url     : https://prove2.me/theorems/e5be4c10-afcc-5500-9618-7f78a721a209
-- title:
--   BN: gram le
-- statement:
--   **CG05.** Theorem `thm:gram`. Named `gram_le` because `BN.gram` is already
--   the planar Gram matrix in `BN.M.HalfPlane`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L556-L620
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L556-L620

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem BN.gram_le [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart X i j) ^ 2 ≤
      turanFactor G * inner X X := by sorry
