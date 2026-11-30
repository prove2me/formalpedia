-- Prove2me | Theorems.hex_de.hex_fc.Thm_GlobalTheory_LocStab_norm_unit
-- name    : GlobalTheory.LocStab.norm_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:10:11.724771+00:00
-- url     : https://prove2.me/theorems/defcdcde-bfe6-5fe8-9187-9fefb77f9c86
-- title:
--   Loc Stab: norm unit
-- statement:
--   The Loc Stab construction uses the norm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankLocalFieldEqCardDecompositionGroup.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankLocalFieldEqCardDecompositionGroup.lean#L72-L75

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocStab.norm_unit (c : E →+* PadicAlgCl l) (v : HeightOneSpectrum (𝓞 E))
    (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1) {d : 𝓞 E} (hd : d ∉ v.asIdeal) :
    ‖c (d : E)‖ = 1 := by sorry
