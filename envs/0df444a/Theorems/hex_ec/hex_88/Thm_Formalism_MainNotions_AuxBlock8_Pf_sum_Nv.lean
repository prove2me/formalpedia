-- Prove2me | Theorems.hex_ec.hex_88.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_Nv
-- name    : Formalism.MainNotions.AuxBlock8.Pf.sum_Nv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:45:54.674157+00:00
-- url     : https://prove2.me/theorems/ec880ff4-085d-5445-9a6d-bb1fa5a845dd
-- title:
--   Pf: sum Nv
-- statement:
--   The Pf construction uses the sum Nv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L276-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L276-L280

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

theorem Formalism.MainNotions.AuxBlock8.Pf.sum_Nv (X : Inst D L) (p : ℕ) : ∑ t0 ∈ reps X p, (Nv X p t0 : ℝ) = (D.host.TT.card : ℝ) := by sorry
