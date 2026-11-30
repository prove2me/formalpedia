-- Prove2me | Theorems.hex_f7.hex_7b.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_kapL__bi_88427ab3dc72
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr9_kapL__bi_88427ab3dc72
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:55:54.160898+00:00
-- url     : https://prove2.me/theorems/f77ba751-93ea-4383-99cc-0b15caaac08f
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr9 kap L  bi 88427ab3dc72: P2 M Formalism Fourier Decay Alt P Fr9 kap L  bi 88427ab3dc72
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr9 kap L  bi 88427ab3dc72 construction uses the P2 M Formalism Fourier Decay Alt P Fr9 kap L  bi 88427ab3dc72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L509-L514
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L509-L514

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_9f.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteLevelZeroElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr9
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
  {r : ℕ}
variable {L : LevelData A r} {f : FrameData S A}

theorem P2M_Formalism_FourierDecayAlt_P_Fr9_kapL__bi_88427ab3dc72 : (kapL L : SlopeTestRemainingChoices S A) * io L.ζbi = io L.ζi * io L.GGi := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr9».«kapL_ζbi» := P2M_Formalism_FourierDecayAlt_P_Fr9_kapL__bi_88427ab3dc72
