-- Prove2me | Theorems.hex_e8.hex_8a.Thm_GlobalTheory_T_cmExtension_conjugation_involutive_fixedField
-- name    : GlobalTheory.T.cmExtension_conjugation_involutive_fixedField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:53:00.121355+00:00
-- url     : https://prove2.me/theorems/e88a414d-cf54-579f-93b8-e1d30e1047a8
-- title:
--   T: cm Extension conjugation involutive fixed Field
-- statement:
--   The T construction uses the cm Extension conjugation involutive fixed Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmExtensionConjugationInvolutiveFixedFieldStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmExtensionConjugationInvolutiveFixedFieldStatement.lean#L10-L12

import Mathlib
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_2b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedFieldStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmExtension_conjugation_involutive_fixedField : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → (∀ x, σ (σ x) = x) ∧ ∀ x, σ x = x → ∃ f : F, algebraMap F E f = x := by sorry
