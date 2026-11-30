-- Prove2me | Theorems.hex_df.hex_84.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmR_coe
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.TmR_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:31:54.590728+00:00
-- url     : https://prove2.me/theorems/df845f4a-0197-4f6d-95cd-b9f433b1f73c
-- title:
--   Pf: Tm R coe
-- statement:
--   The Pf construction uses the Tm R coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HeckeValueEstimateOfRecordValue.lean#L96-L97

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.TmR_coe (hT : RestTmFQ X) (v : X.Pl) (j i : ℕ) (F : X.FQ j) :
    ((TmR X hT v j i F : X.FQ j) : X.Fm j) = X.Tm v i j F := by sorry
