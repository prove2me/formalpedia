-- Prove2me | Theorems.hex_f1.hex_9b.Thm_Formalism_FourierDecayAlt_P_PBL_final_cmp
-- name    : Formalism.FourierDecayAlt.P.PBL.final_cmp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:09.457004+00:00
-- url     : https://prove2.me/theorems/f19be523-bfea-537a-9e8a-3a7de65304be
-- title:
--   PBL: final cmp
-- statement:
--   The PBL construction uses the final cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneAddPowLeExp.lean#L57-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneAddPowLeExp.lean#L57-L85

import Definitions.hex_7d.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopRatio
import Definitions.hex_e0.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutIntervalLong
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_46.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneAddPowLeExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField Finset
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBL.final_cmp (Pa x0 F q TT sA E1 qw : ℝ) (hPa : 0 ≤ Pa) (hx0 : 0 < x0) (hF0 : 0 < F) (hq : 0 < q) (hTT : 0 < TT)
    (hsA : 0 ≤ sA) (hE1 : 0 < E1) (hE1sq : E1 ^ 2 = Real.exp 1) (hP2 : Pa ^ 2 ≤ E1 * (sA ^ 2 * q))
    (hx : x0 ^ 2 ≤ q / TT) (hF : F ^ 2 ≤ E1) (hqw : E1⁻¹ * q ≤ qw) :
    Pa ≤ Real.exp 1 * sA * (√TT)⁻¹ * (qw / (x0 * F)) := by sorry
