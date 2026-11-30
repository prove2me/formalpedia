-- Prove2me | Theorems.hex_f9.hex_eb.Thm_GlobalTheory_DetRootRows_exists_baseRing_of_conjugation_fixed_tensor
-- name    : GlobalTheory.DetRootRows.exists_baseRing_of_conjugation_fixed_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:51:07.839127+00:00
-- url     : https://prove2.me/theorems/f9eb2034-4b23-57b5-8b3b-831528b5cab4
-- title:
--   Det Root Rows: exists base Ring of conjugation fixed tensor
-- statement:
--   The Det Root Rows construction uses the exists base Ring of conjugation fixed tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/ExistsBaseRingOfConjugationFixedTensor.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/ExistsBaseRingOfConjugationFixedTensor.lean#L14-L36

import Mathlib
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ExistsBaseRingOfConjugationFixedTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetRootRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DetRootRows.exists_baseRing_of_conjugation_fixed_tensor {F E R : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) (htr : ∀ x, ∃ t, algebraMap F E t = x + σ x) (y : R ⊗[F] E) (hy : sigR R σ y = y) :
    ∃ a : R, algebraMap R (R ⊗[F] E) a = y := by sorry
