-- Prove2me | Theorems.hex_ea.hex_bc.Thm_RMT_MatrixBilinearNet_exists_codomain_near
-- name    : RMT.MatrixBilinearNet.exists_codomain_near
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:02.158632+00:00
-- url     : https://prove2.me/theorems/eabc878c-73a9-501d-87b8-0f294354df49
-- title:
--   Matrix Bilinear Net: exists codomain near
-- statement:
--   The Matrix Bilinear Net construction uses the exists codomain near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L535-L540
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L535-L540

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
omit [MeasurableSpace Ω]

theorem RMT.MatrixBilinearNet.exists_codomain_near {m n : ℕ} {ε : ℝ}
    (N : MatrixBilinearNet m n ε) {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ euclideanUnitSphere m) :
    ∃ y₀ ∈ N.codomainNet, ‖y - y₀‖ ≤ ε := by sorry
