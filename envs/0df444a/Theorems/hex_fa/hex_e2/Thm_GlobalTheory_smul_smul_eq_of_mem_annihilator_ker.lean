-- Prove2me | Theorems.hex_fa.hex_e2.Thm_GlobalTheory_smul_smul_eq_of_mem_annihilator_ker
-- name    : GlobalTheory.smul_smul_eq_of_mem_annihilator_ker
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:05.789538+00:00
-- url     : https://prove2.me/theorems/fae242ba-4b7d-55d7-a4c6-626f009a9d7a
-- title:
--   Global Theory: smul smul eq of mem annihilator ker
-- statement:
--   The Global Theory construction uses the smul smul eq of mem annihilator ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L203-L206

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
variable {R : Type*} [CommRing R]
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']

theorem GlobalTheory.smul_smul_eq_of_mem_annihilator_ker {M : Type*} [AddCommGroup M] [Module R M] [Module D M]
    [IsScalarTower R D M] {ε : D →ₐ[R] R} {Λ : D} (hΛ : Λ ∈ (RingHom.ker ε).annihilator) (m : M)
    (w : D) : w • Λ • m = ε w • Λ • m := by sorry
