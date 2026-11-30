-- Prove2me | Theorems.hex_ed.hex_7e.Thm_GlobalTheory_padicAlgCl_finite_dense_eq_adjoin
-- name    : GlobalTheory.padicAlgCl_finite_dense_eq_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:44:45.08168+00:00
-- url     : https://prove2.me/theorems/ed7ea6af-767c-57ab-abd6-b0b567065e6b
-- title:
--   Global Theory: padic Alg Cl finite dense eq adjoin
-- statement:
--   The Global Theory construction uses the padic Alg Cl finite dense eq adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PadicAlgClFiniteDenseEqAdjoin.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PadicAlgClFiniteDenseEqAdjoin.lean#L7-L26

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_35.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicAlgClFiniteDenseEqAdjoin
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

theorem GlobalTheory.padicAlgCl_finite_dense_eq_adjoin : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l) (K : IntermediateField ℚ_[l] (PadicAlgCl l)), (∀ x, c x ∈ K) → FiniteDimensional ℚ_[l] K → (K : Set (PadicAlgCl l)) ⊆ closure (Set.range c) → K = IntermediateField.adjoin ℚ_[l] (Set.range c) := by sorry
