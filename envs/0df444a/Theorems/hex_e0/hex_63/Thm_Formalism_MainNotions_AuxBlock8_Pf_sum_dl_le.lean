-- Prove2me | Theorems.hex_e0.hex_63.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_dl_le
-- name    : Formalism.MainNotions.AuxBlock8.Pf.sum_dl_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:46:00.492729+00:00
-- url     : https://prove2.me/theorems/e0632420-09fb-5b7a-bfa1-435737bdb4d8
-- title:
--   Pf: sum dl le
-- statement:
--   The Pf construction uses the sum dl le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L289-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L289-L315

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

theorem Formalism.MainNotions.AuxBlock8.Pf.sum_dl_le (X : Inst D L) (K : Consts) (hK : K.Nonneg) (p : ℕ) (hp : p.Prime) :
    ∑ t0 ∈ reps X p, dl X K p t0 ≤ 2 * K.dl1 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a +
      4 * K.dl2 * (D.R.f : ℝ) * Real.logb p L.sc.a ^ 2 := by sorry
