-- Prove2me | Theorems.hex_df.hex_74.Thm_GlobalTheory_T_exists_algEquiv_map_valuationSubring_over_prime
-- name    : GlobalTheory.T.exists_algEquiv_map_valuationSubring_over_prime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:44.565832+00:00
-- url     : https://prove2.me/theorems/df74cbd2-ebc9-5d25-9ce5-ed8201df0958
-- title:
--   T: exists alg Equiv map valuation Subring over prime
-- statement:
--   The T construction uses the exists alg Equiv map valuation Subring over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOverPrimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOverPrimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOverPrime
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOverPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algEquiv_map_valuationSubring_over_prime : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (A B : ValuationSubring Ω), ((p : ℕ) : Ω) ∈ A.nonunits → ((p : ℕ) : Ω) ∈ B.nonunits → ∃ σ : Ω ≃ₐ[ℚ] Ω, ∀ x, σ x ∈ B ↔ x ∈ A := by sorry
