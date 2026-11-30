-- Prove2me | Theorems.hex_f9.hex_5a.Thm_AnalyticReference_An_posDef_of_inv_ge
-- name    : AnalyticReference.An.posDef_of_inv_ge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:40:15.746274+00:00
-- url     : https://prove2.me/theorems/f95a3f69-12a7-5206-a4ae-91ea5afaf51e
-- title:
--   An: pos Def of inv ge
-- statement:
--   The An construction uses the pos Def of inv ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/TraceMulReNonneg.lean#L91-L95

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

theorem AnalyticReference.An.posDef_of_inv_ge {Γ : Matrix (Fin r) (Fin r) ℂ} {c : ℝ} (hc : 0 < c)
    (h : (Γ⁻¹ - (c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef) : Γ.PosDef := by sorry
