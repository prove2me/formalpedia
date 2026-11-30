-- Prove2me | Theorems.hex_e2.hex_0b.Thm_GlobalTheory_SUVol_LieMeas_abs_det_re_trace
-- name    : GlobalTheory.SUVol.LieMeas.abs_det_re_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:57:47.98139+00:00
-- url     : https://prove2.me/theorems/e20bc34c-f8e1-5ff4-bf58-e164e4ea0468
-- title:
--   Lie Meas: abs det re trace
-- statement:
--   The Lie Meas construction uses the abs det re trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L82-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianVolumeLieBasis.lean#L82-L141

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.LieMeas
open MeasureTheory Matrix
open scoped ENNReal

theorem GlobalTheory.SUVol.LieMeas.abs_det_re_trace {r : ℕ} (D : Matrix (Fin r) (Fin r) ℂ) (hD : D * D = 1)
    (hDc : D.map (starRingEnd ℂ) = D)
    (Y : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hli : LinearIndependent ℝ Y)
    (hY : ∀ i, (Y i)ᵀ * D + D * (Y i).map (starRingEnd ℂ) = 0 ∧ (Y i).trace = 0) :
    |(Matrix.of fun i j => (trace (Y i * (Y j)ᴴ)).re).det| =
      ‖(Matrix.of fun i j => trace (Y i * Y j)).det‖ := by sorry
