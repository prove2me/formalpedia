-- Prove2me | Theorems.hex_e5.hex_de.Thm_GlobalTheory_T_padicTensorUnramifiedFrobTwist_iterate_degree
-- name    : GlobalTheory.T.padicTensorUnramifiedFrobTwist_iterate_degree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:25:35.793209+00:00
-- url     : https://prove2.me/theorems/e5de8a02-95d1-575c-a030-5b4ecd7d1931
-- title:
--   T: padic Tensor Unramified Frob Twist iterate degree
-- statement:
--   The T construction uses the padic Tensor Unramified Frob Twist iterate degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicTensorUnramifiedFrobTwistIterateDegreeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicTensorUnramifiedFrobTwistIterateDegreeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorUnramifiedFrobTwistIterateDegree
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicTensorUnramifiedFrobTwistIterateDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField Matrix GlobalTheory.LKRes
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padicTensorUnramifiedFrobTwist_iterate_degree : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ), 0 < r → ∀ x : KQ p K r, (⇑(sigKQ p K r))^[r] x = x := by sorry
