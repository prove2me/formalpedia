-- Prove2me | Theorems.hex_fb.hex_92.Thm_RMT_exists_centeredMatrixBilinearNet
-- name    : RMT.exists_centeredMatrixBilinearNet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:34.305674+00:00
-- url     : https://prove2.me/theorems/fb9241f8-4703-5c37-95b2-1a8188ea8f34
-- title:
--   RMT: exists centered Matrix Bilinear Net
-- statement:
--   The RMT construction uses the exists centered Matrix Bilinear Net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L559-L592
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L559-L592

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

theorem RMT.exists_centeredMatrixBilinearNet {m n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ N : CenteredMatrixBilinearNet m n ε,
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (ε / 2) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (ε / 2) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m))) := by sorry
