-- Prove2me | Theorems.hex_e6.hex_9c.Thm_GlobalTheory_KroneckerCongruence_eOm_intCast
-- name    : GlobalTheory.KroneckerCongruence.eOm_intCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:42.541468+00:00
-- url     : https://prove2.me/theorems/e69c3ba6-bd4e-4752-89c4-3a134bb22ec0
-- title:
--   Kronecker Congruence: e Om int Cast
-- statement:
--   The Kronecker Congruence construction uses the e Om int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L110-L111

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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KroneckerCongruence.eOm_intCast (hε : Function.Injective ε) (z : ℤ) : eOm ε z = 1 := by sorry
