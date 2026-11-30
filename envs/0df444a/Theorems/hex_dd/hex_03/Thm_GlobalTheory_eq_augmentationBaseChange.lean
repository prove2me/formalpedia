-- Prove2me | Theorems.hex_dd.hex_03.Thm_GlobalTheory_eq_augmentationBaseChange
-- name    : GlobalTheory.eq_augmentationBaseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:28.14436+00:00
-- url     : https://prove2.me/theorems/dd03808a-e01b-4490-8007-6fe042359f06
-- title:
--   Global Theory: eq augmentation Base Change
-- statement:
--   The Global Theory construction uses the eq augmentation Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L381-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L381-L383

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}

theorem GlobalTheory.eq_augmentationBaseChange {ε : D →ₐ[R] R} {ε' : K ⊗[R] D →ₐ[K] K}
    (h : ∀ d, ε' (1 ⊗ₜ d) = algebraMap R K (ε d)) : ε' = augmentationBaseChange K ε := by sorry
