-- Prove2me | Theorems.hex_dc.hex_83.Thm_Formalism_MainNotions_AuxBlock8_Pf_gain_bound_all_of_star
-- name    : Formalism.MainNotions.AuxBlock8.Pf.gain_bound_all_of_star
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:25.213084+00:00
-- url     : https://prove2.me/theorems/dc8387b7-1c4f-5e43-b864-062e8c629dd6
-- title:
--   Pf: gain bound all of star
-- statement:
--   The Pf construction uses the gain bound all of star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L730-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L730-L737

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.gain_bound_all_of_star (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K (Ce + 1) C bo) (h9 : adm9 D L X Ce) (hStar : StarAll X K C bo) : GainBoundAllUniform X K C bo := by sorry
