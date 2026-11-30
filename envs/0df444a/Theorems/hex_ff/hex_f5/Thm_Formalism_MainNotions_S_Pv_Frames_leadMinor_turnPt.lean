-- Prove2me | Theorems.hex_ff.hex_f5.Thm_Formalism_MainNotions_S_Pv_Frames_leadMinor_turnPt
-- name    : Formalism.MainNotions.S.Pv.Frames.leadMinor_turnPt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:17.381305+00:00
-- url     : https://prove2.me/theorems/fff53eca-1d22-4624-a7d4-d08b9f854dc3
-- title:
--   Frames: lead Minor turn Pt
-- statement:
--   The Frames construction uses the lead Minor turn Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/FramesPt.lean#L88-L102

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

theorem Formalism.MainNotions.S.Pv.Frames.leadMinor_turnPt {r : ℕ} (p : Point ℂ (r + 1)) (l : ℕ) (hl : l ≤ r + 1) :
    Complex.normSq (leadMinor (ptMat (turnPt p)) l hl) = Complex.normSq (leadMinor (ptMat p) l hl) := by sorry
