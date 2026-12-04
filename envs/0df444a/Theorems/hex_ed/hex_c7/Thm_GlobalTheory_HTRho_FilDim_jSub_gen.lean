-- Prove2me | Theorems.hex_ed.hex_c7.Thm_GlobalTheory_HTRho_FilDim_jSub_gen
-- name    : GlobalTheory.HTRho.FilDim.jSub_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:20.412499+00:00
-- url     : https://prove2.me/theorems/edc7fb22-fcab-5ddf-8a2d-ec805f1490de
-- title:
--   Fil Dim: j Sub gen
-- statement:
--   The Fil Dim construction uses the j Sub gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoidAlgebraActionViaRingActionApply.lean#L46-L53

import Mathlib
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_57.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoidAlgebraActionViaRingActionApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.FilDim
variable {k H O C : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O] [CommRing C] [Algebra C O]

theorem GlobalTheory.HTRho.FilDim.jSub_gen {ι β : Type*} [Fintype β] (σ : O →+* Module.End k H) (χ : ι → C →+* k)
    {X : Submodule k H} (lam : β → k) (c : β → C) {x : H} (hx : x ∈ X)
    (h : ∀ i, ∑ l, lam l * χ i (c l) = 0) :
    ∑ l, lam l • σ (algebraMap C O (c l)) x ∈ jSub σ χ X := by sorry
