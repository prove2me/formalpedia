-- Prove2me | Theorems.hex_e7.hex_79.Thm_GlobalTheory_TensSpanIrr_atPl_local_sub
-- name    : GlobalTheory.TensSpanIrr.atPl_local_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:03:31.318046+00:00
-- url     : https://prove2.me/theorems/e7796cf0-d6ad-507b-bbeb-175110107ddc
-- title:
--   Tens Span Irr: at Pl local sub
-- statement:
--   The Tens Span Irr construction uses the at Pl local sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean#L14-L32

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_0f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensSpanIrr
open GlobalTheory.RealLift GlobalTheory.KFixIrr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.TensSpanIrr.atPl_local_sub (H : ι → Submodule ℂ V) (w : ι) (y : ⨂[ℂ] _ : ι, V) (hy : y ∈ tensSpan H) :
    ∃ s : Finset (H w), ∀ f g : Module.End ℂ V, (∀ m ∈ s, f m = g m) →
      atPl (V := fun _ : ι => V) w f y = atPl (V := fun _ : ι => V) w g y := by sorry
