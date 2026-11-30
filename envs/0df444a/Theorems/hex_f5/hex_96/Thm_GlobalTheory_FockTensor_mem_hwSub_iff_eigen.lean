-- Prove2me | Theorems.hex_f5.hex_96.Thm_GlobalTheory_FockTensor_mem_hwSub_iff_eigen
-- name    : GlobalTheory.FockTensor.mem_hwSub_iff_eigen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:31:18.330162+00:00
-- url     : https://prove2.me/theorems/f5962bd3-06b2-5877-bd57-7b524c07f9a3
-- title:
--   Fock Tensor: mem hw Sub iff eigen
-- statement:
--   The Fock Tensor construction uses the mem hw Sub iff eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormProportionalOfIrreducible.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormProportionalOfIrreducible.lean#L26-L31

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormProportionalOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible

theorem GlobalTheory.FockTensor.mem_hwSub_iff_eigen {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (μ : Ix p q → ℚ) (v : V) :
    v ∈ hwSub act μ ↔ (∀ a, act (Eab a a) v = ((μ a : ℚ) : ℂ) • v) ∧
      ∀ a b, posC a b → act (Eab a b) v = (0 : ℂ) • v := by sorry
