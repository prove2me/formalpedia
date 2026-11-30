-- Prove2me | Theorems.hex_e5.hex_f2.Thm_GlobalTheory_FrameIndep_theta_mem
-- name    : GlobalTheory.FrameIndep.theta_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:05.03083+00:00
-- url     : https://prove2.me/theorems/e5f208d0-1da1-404d-a5fe-f6be2ea7d431
-- title:
--   Frame Indep: theta mem
-- statement:
--   The Frame Indep construction uses the theta mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L233-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L233-L240

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate

theorem GlobalTheory.FrameIndep.theta_mem {ι : Type} [Fintype ι] {r p : ℕ} (Y : WW ι r)
    (hY : ∀ t, (blk Y t).trace = 0 ∧ IsSkew (sgnMat r p) (blk Y t)) (t : ι) :
    (blk (cjW (fun _ => sgnMat r p) (fun _ => sgnMat r p) Y) t).trace = 0 ∧
      IsSkew (sgnMat r p) (blk (cjW (fun _ => sgnMat r p) (fun _ => sgnMat r p) Y) t) := by sorry
