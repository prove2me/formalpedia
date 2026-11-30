-- Prove2me | Theorems.hex_e6.hex_15.Thm_GlobalTheory_RedFixed_fixed_tensor
-- name    : GlobalTheory.RedFixed.fixed_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:49.717831+00:00
-- url     : https://prove2.me/theorems/e6155266-5b77-4e21-9c0a-bd0fd19e0340
-- title:
--   Red Fixed: fixed tensor
-- statement:
--   The Red Fixed construction uses the fixed tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusFixedTensorEqConstant.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusFixedTensorEqConstant.lean#L43-L64

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusFixedTensorEqConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RedFixed
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.RedFixed.fixed_tensor {k C : Type} [Field k] [Field C] [CharP C l] [Algebra (ZMod l) k] [Algebra (ZMod l) C]
    (f : C →ₗ[ZMod l] C) (hf : ∀ x, f x = x ^ l) (y : k ⊗[ZMod l] C) (hy : f.lTensor k y = y) :
    ∃ c : k, y = c ⊗ₜ[ZMod l] (1 : C) := by sorry
