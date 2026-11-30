-- Prove2me | Theorems.hex_e1.hex_4e.Thm_Formalism_MainNotions_N_Ln34_framepf_cc_subst
-- name    : Formalism.MainNotions.N.Ln34.framepf_cc_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:00.863203+00:00
-- url     : https://prove2.me/theorems/e14e6ea4-af89-5b25-8443-01d5b1556d2c
-- title:
--   Ln34: framepf cc subst
-- statement:
--   The Ln34 construction uses the framepf cc subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfMat.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfMat.lean#L12-L23

import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_fe.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open PowerSeries DualFramesAlt.FrameAbs
variable {O : Type} [CommRing O] [IsDomain O] {d : ℕ}

theorem Formalism.MainNotions.N.Ln34.framepf_cc_subst (Fs g : PowerSeries O) :
    constantCoeff (subst ((X : PowerSeries O) * Fs) g) = constantCoeff g := by sorry
