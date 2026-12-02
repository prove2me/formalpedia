-- Prove2me | Theorems.hex_e1.hex_24.Thm_Formalism_MainNotions_Pk_muRank_pk
-- name    : Formalism.MainNotions.Pk.muRank_pk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:43:51.085737+00:00
-- url     : https://prove2.me/theorems/e124e684-5b62-516e-8caf-65aee87822aa
-- title:
--   Pk: mu Rank pk
-- statement:
--   The Pk construction uses the mu Rank pk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LinkGLOBALPk.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/LinkGLOBALPk.lean#L47-L52

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Theorems.hex_ee.hex_3c.Thm_Formalism_MainNotions_muRank_pk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory

theorem Formalism.MainNotions.Pk.muRank_pk (𝒞 : FamClass) (C0 eL C3 crystallineComparison C22 : ℝ) (heL : 0 ≤ eL) (hC0 : 1 ≤ C0) (h : FamGL 𝒞 C0 eL C3 crystallineComparison C22) :
    Closed 𝒞 fun Fm CH => TuSize Fm → ChosenE Fm C0 CH → NuFullF Fm ∧ J.MuRank Fm := by sorry
