-- Prove2me | Theorems.hex_e1.hex_5a.Thm_Formalism_MainNotions_S_Pv_Frames_ptMat_turnPt
-- name    : Formalism.MainNotions.S.Pv.Frames.ptMat_turnPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:58:55.922273+00:00
-- url     : https://prove2.me/theorems/e15abfc1-7919-5be6-aeb7-82368319bf15
-- title:
--   Frames: pt Mat turn Pt
-- statement:
--   The Frames construction uses the pt Mat turn Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L52-L56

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

theorem Formalism.MainNotions.S.Pv.Frames.ptMat_turnPt {r : ℕ} (p : Point ℂ (r + 1)) (a b : Fin (r + 1)) :
    ptMat (turnPt p) a b = (-1 : ℂ) ^ r * (-Complex.I) ^ (a.val + b.val) * ptMat p a b := by sorry
