-- Prove2me | Theorems.hex_f4.hex_fb.Thm_AnalyticReference_An_logdet_dual_ge
-- name    : AnalyticReference.An.logdet_dual_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:23:17.906968+00:00
-- url     : https://prove2.me/theorems/f4fb6065-52d4-4c36-94f4-f16a36c9fbb4
-- title:
--   An: logdet dual ge
-- statement:
--   The An construction uses the logdet dual ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L149-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L149-L181

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}

theorem AnalyticReference.An.logdet_dual_ge {Y : Matrix (Fin k) (Fin k) ℂ} (hY : Y.PosDef) (B C : Matrix (Fin k) (Fin r) ℂ)
    (hM : (Cᴴ * Y * C).PosDef) (hG : (Bᴴ * Y⁻¹ * B).PosDef) (hN : (Cᴴ * B).det ≠ 0) :
    2 * Real.log ‖(Cᴴ * B).det‖ - Real.log (Cᴴ * Y * C).det.re ≤ Real.log (Bᴴ * Y⁻¹ * B).det.re := by sorry
