-- Prove2me | Theorems.hex_f9.hex_88.Thm_GlobalTheory_AdelicU_normInf_one_le
-- name    : GlobalTheory.AdelicU.normInf_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:33:16.690099+00:00
-- url     : https://prove2.me/theorems/f9888a4a-ece1-55cc-8d0e-5bb087f879bf
-- title:
--   Adelic U: norm Inf one le
-- statement:
--   The Adelic U construction uses the norm Inf one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L246-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EventuallyNormFinLeOne.lean#L246-L249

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
variable (w : InfinitePlace F)
variable {F w}
variable (F w)

theorem GlobalTheory.AdelicU.normInf_one_le {n : Type} [Fintype n] [DecidableEq n] :
    normInf F w (1 : Matrix n n (w.Completion ⊗[F] E)) ≤ 1 := by sorry
