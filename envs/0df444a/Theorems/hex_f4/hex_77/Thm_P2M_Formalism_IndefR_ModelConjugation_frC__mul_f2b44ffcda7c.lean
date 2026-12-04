-- Prove2me | Theorems.hex_f4.hex_77.Thm_P2M_Formalism_IndefR_ModelConjugation_frC__mul_f2b44ffcda7c
-- name    : P2M_Formalism_IndefR_ModelConjugation_frC__mul_f2b44ffcda7c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:47.501943+00:00
-- url     : https://prove2.me/theorems/f47738fd-fb1c-552d-9b7f-f76defa09050
-- title:
--   P2 M Formalism Indef R Model Conjugation fr C  mul f2b44ffcda7c: P2 M Formalism Indef R Model Conjugation fr C  mul f2b44ffcda7c
-- statement:
--   The P2 M Formalism Indef R Model Conjugation fr C  mul f2b44ffcda7c construction uses the P2 M Formalism Indef R Model Conjugation fr C  mul f2b44ffcda7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L135-L138

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_Formalism_IndefR_ModelConjugation_frC__mul_f2b44ffcda7c (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (τ : D.what₂.Tau) : frC' X τ * frC X τ = 1 := by sorry

alias «Formalism».«IndefR».«ModelConjugation».«frC'_mul» := P2M_Formalism_IndefR_ModelConjugation_frC__mul_f2b44ffcda7c
