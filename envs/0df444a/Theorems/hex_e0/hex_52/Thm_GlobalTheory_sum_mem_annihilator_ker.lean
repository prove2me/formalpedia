-- Prove2me | Theorems.hex_e0.hex_52.Thm_GlobalTheory_sum_mem_annihilator_ker
-- name    : GlobalTheory.sum_mem_annihilator_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:46:06.036023+00:00
-- url     : https://prove2.me/theorems/e0522ff5-94f6-5587-b503-c573d914755c
-- title:
--   Global Theory: sum mem annihilator ker
-- statement:
--   The Global Theory construction uses the sum mem annihilator ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L236-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L236-L248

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

theorem GlobalTheory.sum_mem_annihilator_ker {G : Type*} [Group G] [Fintype G] {ε : D →ₐ[R] R} (y : G →* D)
    (hy : ∀ g, ε (y g) = 1) (hspan : Submodule.span R (Set.range y) = ⊤) :
    ∑ g, y g ∈ (RingHom.ker ε).annihilator ∧ ε (∑ g, y g) = Fintype.card G := by sorry
