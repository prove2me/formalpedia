-- Prove2me | Theorems.hex_f8.hex_b5.Thm_Formalism_MainNotions_AuxBlock8_Pf_capU_bounds
-- name    : Formalism.MainNotions.AuxBlock8.Pf.capU_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:04:33.248534+00:00
-- url     : https://prove2.me/theorems/f8b59ca0-aa1c-449f-ac8c-f2b656eeb65c
-- title:
--   Pf: cap U bounds
-- statement:
--   The Pf construction uses the cap U bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean#L81-L89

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

theorem Formalism.MainNotions.AuxBlock8.Pf.capU_bounds (P : ParameterChoice' D L) (X : Inst D L) (b : HH D → ℤ) (hb : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ))
    (p j : ℕ) (hj : j ∈ SizeData₂.lifts D) (s : HH D) (e : ℕ) :
    0 ≤ capU X b p j s e ∧ capU X b p j s e ≤ fill X b j (partner D p s e) + cG L := by sorry
