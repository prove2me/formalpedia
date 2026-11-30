-- Prove2me | Theorems.hex_ef.hex_64.Thm_GlobalTheory_prod_primesBelow_zeta_two_add_le_two
-- name    : GlobalTheory.prod_primesBelow_zeta_two_add_le_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:35:08.721148+00:00
-- url     : https://prove2.me/theorems/ef640afb-fe3e-470d-8abb-909c22511cf7
-- title:
--   Global Theory: prod primes Below zeta two add le two
-- statement:
--   The Global Theory construction uses the prod primes Below zeta two add le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwo.lean#L42-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowZetaTwoAddLeTwo.lean#L42-L76

import Mathlib
import Definitions.hex_66.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowZetaTwoAddLeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.prod_primesBelow_zeta_two_add_le_two :
    ∀ (s : ℝ), 0 ≤ s → ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ (2 * (1 + s)))⁻¹ ≤ 2 := by sorry
