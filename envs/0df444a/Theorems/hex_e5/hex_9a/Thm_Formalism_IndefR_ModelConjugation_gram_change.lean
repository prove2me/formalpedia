-- Prove2me | Theorems.hex_e5.hex_9a.Thm_Formalism_IndefR_ModelConjugation_gram_change
-- name    : Formalism.IndefR.ModelConjugation.gram_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:37.814846+00:00
-- url     : https://prove2.me/theorems/e59a643c-8e5c-5be1-ad59-327eb26331b6
-- title:
--   Model Conjugation: gram change
-- statement:
--   The Model Conjugation construction uses the gram change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L140-L150

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_e1.hex_f1.Thm_Formalism_DivisionValues_StepBAux_gram_change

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

theorem Formalism.IndefR.ModelConjugation.gram_change (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (v : NumberField.InfinitePlace X.B.I.F) :
    (frC X (X.pl v))ᴴ * gramAt D (D.sp.Y 0) (X.pl v) * frC X (X.pl v) = X.B.I.J.map (X.B.I.φ v) := by sorry
