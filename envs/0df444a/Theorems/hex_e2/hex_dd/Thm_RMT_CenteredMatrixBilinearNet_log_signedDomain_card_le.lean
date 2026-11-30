-- Prove2me | Theorems.hex_e2.hex_dd.Thm_RMT_CenteredMatrixBilinearNet_log_signedDomain_card_le
-- name    : RMT.CenteredMatrixBilinearNet.log_signedDomain_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:04.752161+00:00
-- url     : https://prove2.me/theorems/e2dd858a-7688-5a44-bb3a-48decdee481e
-- title:
--   Centered Matrix Bilinear Net: log signed Domain card le
-- statement:
--   The Centered Matrix Bilinear Net construction uses the log signed Domain card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1192-L1214
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1192-L1214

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

theorem RMT.CenteredMatrixBilinearNet.log_signedDomain_card_le {m n : ℕ}
    (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n)))) :
    log (N.signedDomain.card : ℝ) ≤ 19 * (n : ℝ) := by sorry
