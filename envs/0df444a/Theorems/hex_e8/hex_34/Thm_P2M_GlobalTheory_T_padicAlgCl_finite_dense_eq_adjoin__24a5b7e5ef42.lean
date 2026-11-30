-- Prove2me | Theorems.hex_e8.hex_34.Thm_P2M_GlobalTheory_T_padicAlgCl_finite_dense_eq_adjoin__24a5b7e5ef42
-- name    : P2M_GlobalTheory_T_padicAlgCl_finite_dense_eq_adjoin__24a5b7e5ef42
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:25:08.503029+00:00
-- url     : https://prove2.me/theorems/e8342106-8123-548a-aa68-e736821c11d9
-- title:
--   P2 M Global Theory T padic Alg Cl finite dense eq adjoin  24a5b7e5ef42: P2 M Global Theory T padic Alg Cl finite dense eq adjoin  24a5b7e5ef42
-- statement:
--   The P2 M Global Theory T padic Alg Cl finite dense eq adjoin  24a5b7e5ef42 construction uses the P2 M Global Theory T padic Alg Cl finite dense eq adjoin  24a5b7e5ef42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PadicAlgClFiniteDenseEqAdjoinStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PadicAlgClFiniteDenseEqAdjoinStatement.lean#L9-L10

import Mathlib
import Definitions.hex_35.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicAlgClFiniteDenseEqAdjoin
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicAlgClFiniteDenseEqAdjoinStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_padicAlgCl_finite_dense_eq_adjoin__24a5b7e5ef42 : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l) (K : IntermediateField ℚ_[l] (PadicAlgCl l)), (∀ x, c x ∈ K) → FiniteDimensional ℚ_[l] K → (K : Set (PadicAlgCl l)) ⊆ closure (Set.range c) → K = IntermediateField.adjoin ℚ_[l] (Set.range c) := by sorry

alias «GlobalTheory».«T».«padicAlgCl_finite_dense_eq_adjoin'» := P2M_GlobalTheory_T_padicAlgCl_finite_dense_eq_adjoin__24a5b7e5ef42
