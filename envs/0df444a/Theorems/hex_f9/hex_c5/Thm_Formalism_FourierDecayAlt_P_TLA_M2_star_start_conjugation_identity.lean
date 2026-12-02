-- Prove2me | Theorems.hex_f9.hex_c5.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_start_conjugation_identity
-- name    : Formalism.FourierDecayAlt.P.TLA.M2.star_start_conjugation_identity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:50.252225+00:00
-- url     : https://prove2.me/theorems/f9c5ae70-fb6c-5b6c-b437-0514c1281012
-- title:
--   M2: star start conjugation identity
-- statement:
--   The M2 construction uses the star start conjugation identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L496-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean#L496-L532

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.TLA.M2.star_start_conjugation_identity (L : LevelData A r) (st : Start A) (hL : IsStarLevel L) (h : IsLevelStart L st) (Y : ℂ) :
    L.GG * L.ζi * L.ζbi * star (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y) * (L.ζ * L.ζb * L.GGi) =
      star (L.l0 Y + L.ζb * L.ζi * L.GGi * st.ee Y) - L.TT • (L.ζbi * L.GGi) := by sorry
