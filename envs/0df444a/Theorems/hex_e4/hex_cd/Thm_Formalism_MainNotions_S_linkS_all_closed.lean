-- Prove2me | Theorems.hex_e4.hex_cd.Thm_Formalism_MainNotions_S_linkS_all_closed
-- name    : Formalism.MainNotions.S.linkS_all_closed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:09:08.007176+00:00
-- url     : https://prove2.me/theorems/e4cd7e50-f7e5-5a5a-a17e-a7dd8d65af3f
-- title:
--   S: link S all closed
-- statement:
--   The S construction uses the link S all closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L2043-L2048
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StandingHypothesesHoldFamily.lean#L2043-L2048

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.S.linkS_all_closed (𝒞 : FamClass) (C0 : ℝ) (h1 : 1 ≤ C0) (K : List ℝ → AllC)
    (H : Closed 𝒞 fun Fm _ => ∃ O : AllObj Fm, AllHyp Fm O.At O.Gv O.Cw O.Y O.Zl O.cN O.Vm O.Gm
      (K Fm.cOut).ca (K Fm.cOut).a (K Fm.cOut).n0 (K Fm.cOut).Ca (K Fm.cOut).Cq (K Fm.cOut).C3 (K Fm.cOut).C3' (K Fm.cOut).C4 (K Fm.cOut).settingGapConstant (K Fm.cOut).Cres (K Fm.cOut).A (K Fm.cOut).Cb (K Fm.cOut).C (K Fm.cOut).c7 (K Fm.cOut).cb7 (K Fm.cOut).Cβ (K Fm.cOut).Cf (K Fm.cOut).hilbertNinetyConstant (K Fm.cOut).CB (K Fm.cOut).Co (K Fm.cOut).Cd (K Fm.cOut).Cs (K Fm.cOut).Cg₁ (K Fm.cOut).Cg₂ (K Fm.cOut).cD (K Fm.cOut).C₁ (K Fm.cOut).CL (K Fm.cOut).Ca1 (K Fm.cOut).Cv (K Fm.cOut).K1 (K Fm.cOut).K2 (K Fm.cOut).E₀ (K Fm.cOut).Eg (K Fm.cOut).E₁ (K Fm.cOut).E₂ (K Fm.cOut).E₃ (K Fm.cOut).Gg (K Fm.cOut).GI (K Fm.cOut).K0 (K Fm.cOut).KA (K Fm.cOut).Bq (K Fm.cOut).B1 (K Fm.cOut).B2 (K Fm.cOut).Bgf (K Fm.cOut).Bf (K Fm.cOut).Ss (K Fm.cOut).C₃ C0 h1) :
    Closed 𝒞 fun Fm _ => TuSize Fm → LinkS Fm C0 := by sorry
