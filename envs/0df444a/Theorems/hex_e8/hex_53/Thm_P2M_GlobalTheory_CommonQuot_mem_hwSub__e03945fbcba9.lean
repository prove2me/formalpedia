-- Prove2me | Theorems.hex_e8.hex_53.Thm_P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
-- name    : P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:41:17.196013+00:00
-- url     : https://prove2.me/theorems/e8531d6e-d80b-5516-8de4-603c34d7320f
-- title:
--   P2 M Global Theory Common Quot mem hw Sub  e03945fbcba9: P2 M Global Theory Common Quot mem hw Sub  e03945fbcba9
-- statement:
--   The P2 M Global Theory Common Quot mem hw Sub  e03945fbcba9 construction uses the P2 M Global Theory Common Quot mem hw Sub  e03945fbcba9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonIrreducibleQuotient.lean#L20-L24

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9 (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (μ : Ix p q → ℚ) (v : V) :
    v ∈ hwSub act μ ↔ (∀ a, act (Eab a a) v - ((μ a : ℚ) : ℂ) • v = 0) ∧
      ∀ a b, posC a b → act (Eab a b) v = 0 := by sorry

alias «GlobalTheory».«CommonQuot».«mem_hwSub'» := P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
