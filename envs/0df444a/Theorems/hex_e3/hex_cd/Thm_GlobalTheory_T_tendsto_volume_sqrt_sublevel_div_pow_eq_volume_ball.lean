-- Prove2me | Theorems.hex_e3.hex_cd.Thm_GlobalTheory_T_tendsto_volume_sqrt_sublevel_div_pow_eq_volume_ball
-- name    : GlobalTheory.T.tendsto_volume_sqrt_sublevel_div_pow_eq_volume_ball
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:03.280969+00:00
-- url     : https://prove2.me/theorems/e3cdd672-aec7-53ed-99a5-f16ccd30cedd
-- title:
--   T: tendsto volume sqrt sublevel div pow eq volume ball
-- statement:
--   The T construction uses the tendsto volume sqrt sublevel div pow eq volume ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoVolumeSublevelDivPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoVolumeSublevelDivPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoVolumeSublevelDivPow
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_c5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoVolumeSublevelDivPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tendsto_volume_sqrt_sublevel_div_pow_eq_volume_ball : ∀ (d : ℕ) (N : (Fin d → ℝ) → ℝ), ContinuousAt N 0 → N 0 = 0 → (∀ x, ∑ i, x i ^ 2 ≤ N x) → (∀ x, N x ≤ ∑ i, x i ^ 2 + N x ^ 2 / 4) → Filter.Tendsto (fun r : ℝ => volume {x : Fin d → ℝ | Real.sqrt (N x) ≤ r} / ENNReal.ofReal (r ^ d)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by sorry
