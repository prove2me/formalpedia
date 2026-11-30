-- Prove2me | Theorems.hex_df.hex_6a.Thm_GlobalTheory_FrameIndep_trace_conj
-- name    : GlobalTheory.FrameIndep.trace_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:22:29.558055+00:00
-- url     : https://prove2.me/theorems/df6afdbc-2356-57a1-8b20-fd2a77c2c6e2
-- title:
--   Frame Indep: trace conj
-- statement:
--   The Frame Indep construction uses the trace conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L33-L35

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

theorem GlobalTheory.FrameIndep.trace_conj {r : ℕ} {k l Y : Matrix (Fin r) (Fin r) ℂ} (hlk : l * k = 1) :
    (k * Y * l).trace = Y.trace := by sorry
