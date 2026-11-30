-- Prove2me | Theorems.hex_fd.hex_e4.Thm_RMT_matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
-- name    : RMT.matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:13.405486+00:00
-- url     : https://prove2.me/theorems/fde41c87-f462-5650-bc76-a4e680da668a
-- title:
--   RMT: matrix Operator Norm le two mul of quarter centered quadratic net
-- statement:
--   The standard `ε = 1/4` symmetric matrix-net reduction used in HDP Corollary 4.4.7.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L930-L940
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L930-L940

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.matrixOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net {n : ℕ} {u : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_symm : A.IsSymm)
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, |inner ℝ (A.toEuclideanLin x) x| ≤ u) :
    matrixOperatorNorm A ≤ 2 * u := by sorry
