-- Prove2me | Theorems.hex_f0.hex_01.Thm_UpperTheory_CBC_SmoothnessOfSatakeParameters_not_both
-- name    : UpperTheory.CBC.SmoothnessOfSatakeParameters.not_both
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:08:08.927617+00:00
-- url     : https://prove2.me/theorems/f0014e02-8d26-51b2-b431-7f6232545bb0
-- title:
--   Smoothness Of Satake Parameters: not both
-- statement:
--   The Smoothness Of Satake Parameters construction uses the not both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSSmo.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSSmo.lean#L10-L12

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_eb.hex_f1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSSmo
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_17.hex_52.Thm_Formalism_L2_SG_Pf_AlTieFD_not_both
import Theorems.hex_ff.hex_a9.Thm_Formalism_L2_SG_Pf_LocCP_not_both
import Theorems.hex_c9.hex_e8.Thm_Formalism_MainNotions_Gaps_LG_not_both
import Theorems.hex_c4.hex_e4.Thm_UpperTheory_Reformulated_B_Qf52_not_both

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Published
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SmoothnessOfSatakeParameters

theorem UpperTheory.CBC.SmoothnessOfSatakeParameters.not_both (F : Type) [Field F] [NumberField F] (h : IsTotallyReal F) (h' : IsTotallyComplex F) : False := by sorry
