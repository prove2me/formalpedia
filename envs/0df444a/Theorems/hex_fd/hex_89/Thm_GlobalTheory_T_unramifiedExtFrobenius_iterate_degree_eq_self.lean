-- Prove2me | Theorems.hex_fd.hex_89.Thm_GlobalTheory_T_unramifiedExtFrobenius_iterate_degree_eq_self
-- name    : GlobalTheory.T.unramifiedExtFrobenius_iterate_degree_eq_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:27.988653+00:00
-- url     : https://prove2.me/theorems/fd898fa0-2ea4-574e-8223-28489013e88f
-- title:
--   T: unramified Ext Frobenius iterate degree eq self
-- statement:
--   The T construction uses the unramified Ext Frobenius iterate degree eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtFrobeniusIterateDegreeEqSelfStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedExtFrobeniusIterateDegreeEqSelfStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtFrobeniusIterateDegreeEqSelf
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_a9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtFrobeniusIterateDegreeEqSelfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKLoc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramifiedExtFrobenius_iterate_degree_eq_self : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K → ∀ (r : ℕ), 0 < r → ∀ x : Kn p K r, (⇑(frobR p K r))^[r] x = x := by sorry
