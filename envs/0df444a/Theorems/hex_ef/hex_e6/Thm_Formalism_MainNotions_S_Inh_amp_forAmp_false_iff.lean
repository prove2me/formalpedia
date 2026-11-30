-- Prove2me | Theorems.hex_ef.hex_e6.Thm_Formalism_MainNotions_S_Inh_amp_forAmp_false_iff
-- name    : Formalism.MainNotions.S.Inh.amp_forAmp_false_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:09:31.207253+00:00
-- url     : https://prove2.me/theorems/efe6c883-6e9a-55d3-bd5a-f71ed7a7a873
-- title:
--   Inh: amp for Amp false iff
-- statement:
--   The Inh construction uses the amp for Amp false iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L585-L591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean#L585-L591

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB

theorem Formalism.MainNotions.S.Inh.amp_forAmp_false_iff (D : D7) (large₂ : SizeData₂ D) (C1 : ℝ) :
    ForAmp D large₂ C1 (fun _ _ _ _ _ _ _ _ => False) ↔ ¬ amp_HAmp D large₂ C1 := by sorry
