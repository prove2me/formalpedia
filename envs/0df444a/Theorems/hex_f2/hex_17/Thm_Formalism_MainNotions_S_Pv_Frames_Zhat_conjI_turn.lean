-- Prove2me | Theorems.hex_f2.hex_17.Thm_Formalism_MainNotions_S_Pv_Frames_Zhat_conjI_turn
-- name    : Formalism.MainNotions.S.Pv.Frames.Zhat_conjI_turn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:14.170157+00:00
-- url     : https://prove2.me/theorems/f2175dc3-13ad-546b-9a94-f188889d1c07
-- title:
--   Frames: Zhat conj I turn
-- statement:
--   The Frames construction uses the Zhat conj I turn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L171-L176

import Definitions.hex_5f.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BigCellConjI
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Pv.Frames.Zhat_conjI_turn {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    {g : Mx k r} {p : Point ℂ (r + 1)} (h : ZhatO k r z z' g = ptMat p) :
    Zhat k r z z' (tTi k r * g * tT k r) = ptMat (turnPt p) := by sorry
