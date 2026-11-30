-- Prove2me | Theorems.hex_ef.hex_29.Thm_Formalism_MainNotions_AuxBlock8_Pf_dl_nonneg
-- name    : Formalism.MainNotions.AuxBlock8.Pf.dl_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:59:31.723885+00:00
-- url     : https://prove2.me/theorems/ef2984be-8371-487f-ac55-544c346a148e
-- title:
--   Pf: dl nonneg
-- statement:
--   The Pf construction uses the dl nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L128-L137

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

theorem Formalism.MainNotions.AuxBlock8.Pf.dl_nonneg (X : Inst D L) (K : Consts) (hK : K.Nonneg) (p : ℕ) (hp : p.Prime) (t0 : HH D) :
    0 ≤ dl X K p t0 := by sorry
