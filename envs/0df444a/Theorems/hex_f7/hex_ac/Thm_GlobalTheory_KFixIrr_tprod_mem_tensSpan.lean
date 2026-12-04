-- Prove2me | Theorems.hex_f7.hex_ac.Thm_GlobalTheory_KFixIrr_tprod_mem_tensSpan
-- name    : GlobalTheory.KFixIrr.tprod_mem_tensSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:28:18.149215+00:00
-- url     : https://prove2.me/theorems/f7ac9a1f-f171-5e04-aeb2-cd34607faa93
-- title:
--   KFix Irr: tprod mem tens Span
-- statement:
--   The KFix Irr construction uses the tprod mem tens Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemTensSpan.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TprodMemTensSpan.lean#L30-L32

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.KFixIrr

theorem GlobalTheory.KFixIrr.tprod_mem_tensSpan {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V] (H : ι → Submodule ℂ V)
    (f : ι → V) (hf : ∀ w, f w ∈ H w) : PiTensorProduct.tprod ℂ f ∈ tensSpan H := by sorry
