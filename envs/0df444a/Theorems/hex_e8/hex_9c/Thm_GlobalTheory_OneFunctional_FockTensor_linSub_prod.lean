-- Prove2me | Theorems.hex_e8.hex_9c.Thm_GlobalTheory_OneFunctional_FockTensor_linSub_prod
-- name    : GlobalTheory.OneFunctional.FockTensor.linSub_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:25.844232+00:00
-- url     : https://prove2.me/theorems/e89ce41b-9b8b-5b8d-9d3f-3714636f3b79
-- title:
--   Fock Tensor: lin Sub prod
-- statement:
--   The Fock Tensor construction uses the lin Sub prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFock.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFock.lean#L10-L12

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquiv
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum Kronecker Matrix
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.FockTensor

theorem GlobalTheory.OneFunctional.FockTensor.linSub_prod {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (M : ι → Matrix σ σ ℂ)
    (f : ι → MvPolynomial (ι × σ) ℂ) : linSub M (∏ τ, f τ) = ∏ τ, linSub M (f τ) := by sorry
