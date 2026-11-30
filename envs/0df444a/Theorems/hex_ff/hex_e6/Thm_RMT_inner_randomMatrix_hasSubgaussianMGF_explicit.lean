-- Prove2me | Theorems.hex_ff.hex_e6.Thm_RMT_inner_randomMatrix_hasSubgaussianMGF_explicit
-- name    : RMT.inner_randomMatrix_hasSubgaussianMGF_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:46.316871+00:00
-- url     : https://prove2.me/theorems/ffe6eff0-6fe9-52b4-a347-10ce0bb99cc4
-- title:
--   RMT: inner random Matrix has Subgaussian MGF explicit
-- statement:
--   For fixed deterministic vectors `x` and `y`, the bilinear form `⟪A x, y⟫` is a finite
--   independent linear combination of the entries of `A`, hence has a sub-Gaussian MGF certificate.
--   The variance proxy is kept in explicit coefficient-sum form; later net estimates bound it by
--   `K²` on unit balls.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1896-L1921
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1896-L1921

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

theorem RMT.inner_randomMatrix_hasSubgaussianMGF_explicit {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ)
    (hA_subG : ∀ i j, HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    HasSubgaussianMGF
      (fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y)
      (∑ p : Fin m × Fin n,
        Real.toNNReal ((x p.2 * y p.1) ^ 2) *
          Real.toNNReal (K ^ 2)) μ := by sorry
