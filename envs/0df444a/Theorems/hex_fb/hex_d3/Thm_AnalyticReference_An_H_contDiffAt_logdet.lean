-- Prove2me | Theorems.hex_fb.hex_d3.Thm_AnalyticReference_An_H_contDiffAt_logdet
-- name    : AnalyticReference.An.H.contDiffAt_logdet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:24:35.350584+00:00
-- url     : https://prove2.me/theorems/fbd357b4-52a6-4806-849f-43689e4f22c2
-- title:
--   H: cont Diff At logdet
-- statement:
--   The H construction uses the cont Diff At logdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogdet.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogdet.lean#L14-L28

import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
import Definitions.hex_8b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPuncturedStatement
import Definitions.hex_7a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBoundStatement
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_4e.hex_da.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogdet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology Matrix
open scoped ComplexOrder

theorem AnalyticReference.An.H.contDiffAt_logdet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} {m : WithTop ℕ∞}
    {Γ : E → Matrix (Fin r) (Fin r) ℂ} {t : E} (h : ∀ p q, ContDiffAt ℝ m (fun u => Γ u p q) t) (hp : (Γ t).PosDef) :
    ContDiffAt ℝ m (fun u => Real.log (Γ u).det.re) t := by sorry
