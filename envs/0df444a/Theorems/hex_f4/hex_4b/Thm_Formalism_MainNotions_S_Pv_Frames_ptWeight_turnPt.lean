-- Prove2me | Theorems.hex_f4.hex_4b.Thm_Formalism_MainNotions_S_Pv_Frames_ptWeight_turnPt
-- name    : Formalism.MainNotions.S.Pv.Frames.ptWeight_turnPt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:34.444585+00:00
-- url     : https://prove2.me/theorems/f44b15b5-2790-5805-800e-877d399d6dcb
-- title:
--   Frames: pt Weight turn Pt
-- statement:
--   The Frames construction uses the pt Weight turn Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L85-L86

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

theorem Formalism.MainNotions.S.Pv.Frames.ptWeight_turnPt (k r : ℕ) (T T' : ℝ) (p : Point ℂ (r + 1)) : ptWeight k r T T' (turnPt p) = ptWeight k r T T' p := by sorry
