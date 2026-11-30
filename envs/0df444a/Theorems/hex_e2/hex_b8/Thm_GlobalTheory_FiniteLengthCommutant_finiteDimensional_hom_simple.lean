-- Prove2me | Theorems.hex_e2.hex_b8.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_hom_simple
-- name    : GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom_simple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:06.812111+00:00
-- url     : https://prove2.me/theorems/e2b8a803-e6a7-4609-9890-ff75d5a632b2
-- title:
--   Finite Length Commutant: finite Dimensional hom simple
-- statement:
--   The Finite Length Commutant construction uses the finite Dimensional hom simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L97-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L97-L128

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom_simple (M N : Type) [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N] [IsSimpleModule R M] [IsSimpleModule R N]
    (hM : Module.rank ℂ M ≤ Cardinal.aleph0) : FiniteDimensional ℂ (M →ₗ[R] N) := by sorry
