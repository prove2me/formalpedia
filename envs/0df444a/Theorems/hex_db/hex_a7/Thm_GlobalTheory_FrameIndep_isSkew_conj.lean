-- Prove2me | Theorems.hex_db.hex_a7.Thm_GlobalTheory_FrameIndep_isSkew_conj
-- name    : GlobalTheory.FrameIndep.isSkew_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:22:28.926129+00:00
-- url     : https://prove2.me/theorems/dba77244-fd33-5673-be82-7cb3135d9681
-- title:
--   Frame Indep: is Skew conj
-- statement:
--   The Frame Indep construction uses the is Skew conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean#L16-L31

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

theorem GlobalTheory.FrameIndep.isSkew_conj {r : ℕ} {D D' k l Y : Matrix (Fin r) (Fin r) ℂ} (hlk : l * k = 1) (hkl : k * l = 1)
    (h : kᵀ * D * cj k = D') (hY : IsSkew D' Y) : IsSkew D (k * Y * l) := by sorry
