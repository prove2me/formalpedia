-- Prove2me | Theorems.hex_df.hex_e8.Thm_GlobalTheory_T_eq_unit_mul_pow_cyclotomic_uniformizer
-- name    : GlobalTheory.T.eq_unit_mul_pow_cyclotomic_uniformizer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:54.466037+00:00
-- url     : https://prove2.me/theorems/dfe8db60-d201-5a71-ab12-15f9be835c81
-- title:
--   T: eq unit mul pow cyclotomic uniformizer
-- statement:
--   The T construction uses the eq unit mul pow cyclotomic uniformizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqUnitMulPowCyclotomicUniformizerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqUnitMulPowCyclotomicUniformizerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqUnitMulPowCyclotomicUniformizer
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_bf.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqUnitMulPowCyclotomicUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_unit_mul_pow_cyclotomic_uniformizer : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω), ∀ b ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), b ≠ 0 → ∃ (n k : ℕ), 1 ≤ n ∧ ∃ u ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), ∃ u' ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), u * u' = 1 ∧ b = u * (T.ζ n - 1) ^ k := by sorry
