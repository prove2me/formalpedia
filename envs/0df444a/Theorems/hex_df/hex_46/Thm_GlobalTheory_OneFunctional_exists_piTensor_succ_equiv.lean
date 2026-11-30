-- Prove2me | Theorems.hex_df.hex_46.Thm_GlobalTheory_OneFunctional_exists_piTensor_succ_equiv
-- name    : GlobalTheory.OneFunctional.exists_piTensor_succ_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:07:02.838754+00:00
-- url     : https://prove2.me/theorems/df46f091-ffd8-5765-b86e-71532a14aa72
-- title:
--   One Functional: exists pi Tensor succ equiv
-- statement:
--   The One Functional construction uses the exists pi Tensor succ equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContractsTensorProductChain.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContractsTensorProductChain.lean#L11-L42

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional

theorem GlobalTheory.OneFunctional.exists_piTensor_succ_equiv (m : ℕ) (F : Fin (m + 1) → Type) [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)] :
    ∃ e : ((⨂[ℂ] j : Fin m, F j.succ) ⊗[ℂ] F 0) ≃ₗ[ℂ] (⨂[ℂ] j, F j),
      ∀ (f : ∀ j, F j), e (PiTensorProduct.tprod ℂ (fun j : Fin m => f j.succ) ⊗ₜ f 0) = PiTensorProduct.tprod ℂ f := by sorry
