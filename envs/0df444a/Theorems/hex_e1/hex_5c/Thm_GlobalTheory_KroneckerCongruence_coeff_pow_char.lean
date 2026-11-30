-- Prove2me | Theorems.hex_e1.hex_5c.Thm_GlobalTheory_KroneckerCongruence_coeff_pow_char
-- name    : GlobalTheory.KroneckerCongruence.coeff_pow_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:44.354738+00:00
-- url     : https://prove2.me/theorems/e15c8138-1f71-4af1-b00a-10b19f47e025
-- title:
--   Kronecker Congruence: coeff pow char
-- statement:
--   The Kronecker Congruence construction uses the coeff pow char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L42-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L42-L77

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {R : Type} [CommRing R]

theorem GlobalTheory.KroneckerCongruence.coeff_pow_char (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x : HahnSeries ℚ R) (n : ℚ) :
    (x ^ p).coeff n = (x.coeff (n / p)) ^ p := by sorry
