-- Prove2me | Theorems.hex_fd.hex_ae.Thm_CompanionTheory_Lime_T3_near_one
-- name    : CompanionTheory.Lime.T3.near_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:55:51.762561+00:00
-- url     : https://prove2.me/theorems/fdaef6c0-1514-4d4e-a7eb-33a787f85b29
-- title:
--   T3: near one
-- statement:
--   The T3 construction uses the near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/OneLeHsG.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/OneLeHsG.lean#L20-L32

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open scoped Matrix.Norms.Frobenius

theorem CompanionTheory.Lime.T3.near_one {n : ℕ} {k u v : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hu : hs (u - 1) ≤ t ^ 2) (hv : hs (v - 1) ≤ t ^ 2) (h : k * u = v) : hs (k - 1) ≤ (4 * t) ^ 2 := by sorry
