-- Prove2me | Theorems.hex_e1.hex_ab.Thm_Formalism_MainNotions_LemmaBAlt_divided_power_source_injective
-- name    : Formalism.MainNotions.LemmaBAlt.divided_power_source_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:26.796181+00:00
-- url     : https://prove2.me/theorems/e1abbcab-2a0b-5b40-8730-1eff3c691f28
-- title:
--   Lemma BAlt: divided power source injective
-- statement:
--   The Lemma BAlt construction uses the divided power source injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L289-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L289-L292

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.divided_power_source_injective (LL : Letters ι) (a b : Fin n) : Function.Injective (dividedPowerSource LL a b) := by sorry
