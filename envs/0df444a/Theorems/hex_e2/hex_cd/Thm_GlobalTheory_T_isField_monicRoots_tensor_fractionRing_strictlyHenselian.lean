-- Prove2me | Theorems.hex_e2.hex_cd.Thm_GlobalTheory_T_isField_monicRoots_tensor_fractionRing_strictlyHenselian
-- name    : GlobalTheory.T.isField_monicRoots_tensor_fractionRing_strictlyHenselian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:56.075335+00:00
-- url     : https://prove2.me/theorems/e2cdef7b-3388-57b2-a423-ae2cf0769aa8
-- title:
--   T: is Field monic Roots tensor fraction Ring strictly Henselian
-- statement:
--   The T construction uses the is Field monic Roots tensor fraction Ring strictly Henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldMonicRootsTensorFractionRingStrictlyHenseStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFieldMonicRootsTensorFractionRingStrictlyHenseStatement.lean#L7-L8

import Mathlib
import Definitions.hex_34.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldMonicRootsTensorFractionRingStrictlyHense
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_28.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldMonicRootsTensorFractionRingStrictlyHenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isField_monicRoots_tensor_fractionRing_strictlyHenselian : ∀ (A O : Type) [CommRing A] [IsDomain A] [CommRing O] [Algebra A O], AIC A → SH O → IndEt A O → IsField (O ⊗[A] FractionRing A) ∧ AIC (O ⊗[A] FractionRing A) := by sorry
