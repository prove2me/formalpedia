-- Prove2me | Theorems.hex_de.hex_02.Thm_Formalism_MainNotions_AuxBlock8_Pf_Icc_ceil_floor_nonempty
-- name    : Formalism.MainNotions.AuxBlock8.Pf.Icc_ceil_floor_nonempty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:00:00.486138+00:00
-- url     : https://prove2.me/theorems/de02980e-08a5-5bf2-a9e3-fe33f5627a37
-- title:
--   Pf: Icc ceil floor nonempty
-- statement:
--   The Pf construction uses the Icc ceil floor nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L286-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SlopeEstimateOfLemmaBSlopeLine.lean#L286-L289

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.Icc_ceil_floor_nonempty (y w : ℝ) (hw : 1 ≤ w) : (Finset.Icc ⌈y⌉ ⌊y + w⌋).Nonempty := by sorry
