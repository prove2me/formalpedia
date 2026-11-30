-- Prove2me | Theorems.hex_fa.hex_f9.Thm_GlobalTheory_AdelicU_heightGL_mul_of_eq_one
-- name    : GlobalTheory.AdelicU.heightGL_mul_of_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:15:47.16447+00:00
-- url     : https://prove2.me/theorems/faf9764d-0134-57a0-9657-fa56e6be9953
-- title:
--   Adelic U: height GL mul of eq one
-- statement:
--   The Adelic U construction uses the height GL mul of eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L465-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L465-L476

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.AdelicU.heightGL_mul_of_eq_one {k : GL n (AF F ⊗[F] E)} (hk : heightGL F k = 1) (g : GL n (AF F ⊗[F] E)) :
    heightGL F (g * k) = heightGL F g ∧ heightGL F (k * g) = heightGL F g := by sorry
