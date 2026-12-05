-- Prove2me | Theorems.hex_fc.hex_72.Thm_P2M_GlobalTheory_Chain_RealIt_TensorGlob_der_span__ccfb58e7542c
-- name    : P2M_GlobalTheory_Chain_RealIt_TensorGlob_der_span__ccfb58e7542c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:24.131365+00:00
-- url     : https://prove2.me/theorems/fc72705c-3911-57b3-b0bd-77240b79ebfb
-- title:
--   P2 M Global Theory Chain Real It Tensor Glob der span  ccfb58e7542c: P2 M Global Theory Chain Real It Tensor Glob der span  ccfb58e7542c
-- statement:
--   The P2 M Global Theory Chain Real It Tensor Glob der span  ccfb58e7542c construction uses the P2 M Global Theory Chain Real It Tensor Glob der span  ccfb58e7542c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGlobalFockIntertwinerTensorRealPlaces.lean#L31-L38

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlobalFockIntertwinerTensorRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.TensorGlob

theorem P2M_GlobalTheory_Chain_RealIt_TensorGlob_der_span__ccfb58e7542c {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    {s : Set E} (hs : Submodule.span ℂ s = ⊤) {s' : Set F} (hs' : Submodule.span ℂ s' = ⊤)
    (f : ℝ → E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (g : E →ₗ[ℂ] F →ₗ[ℂ] ℂ)
    (h : ∀ e ∈ s, ∀ x ∈ s', HasDerivAt (fun t => f t e x) (g e x) 0) (e : E) (x : F) :
    HasDerivAt (fun t => f t e x) (g e x) 0 := by sorry

alias «GlobalTheory».«Chain».«RealIt».«TensorGlob».«der_span₂» := P2M_GlobalTheory_Chain_RealIt_TensorGlob_der_span__ccfb58e7542c
