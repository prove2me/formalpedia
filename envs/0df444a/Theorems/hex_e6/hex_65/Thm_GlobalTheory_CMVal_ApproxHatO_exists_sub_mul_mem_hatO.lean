-- Prove2me | Theorems.hex_e6.hex_65.Thm_GlobalTheory_CMVal_ApproxHatO_exists_sub_mul_mem_hatO
-- name    : GlobalTheory.CMVal.ApproxHatO.exists_sub_mul_mem_hatO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:47:23.792216+00:00
-- url     : https://prove2.me/theorems/e665b558-cbc3-5d21-a1fd-9b177c73b7ce
-- title:
--   Approx Hat O: exists sub mul mem hat O
-- statement:
--   The Approx Hat O construction uses the exists sub mul mem hat O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleApproximationModConductor.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleApproximationModConductor.lean#L9-L34

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproximationModConductor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ApproxHatO

theorem GlobalTheory.CMVal.ApproxHatO.exists_sub_mul_mem_hatO : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ →
    ∀ (y : (Af E)ˣ) (z : Af E), ∃ x : E, (z - algebraMap E (Af E) x) * ((y⁻¹ : (Af E)ˣ) : Af E) ∈ hatO c := by sorry
