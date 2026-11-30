-- Prove2me | Theorems.hex_e9.hex_4b.Thm_GlobalTheory_FlatDescent_mem_of_mem_span_map
-- name    : GlobalTheory.FlatDescent.mem_of_mem_span_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:45.784302+00:00
-- url     : https://prove2.me/theorems/e94bf987-4b14-498b-a459-c0c82afad60d
-- title:
--   Flat Descent: mem of mem span map
-- statement:
--   The Flat Descent construction uses the mem of mem span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMemSpanRingOfIntegersMapNumberField.lean#L34-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMemSpanRingOfIntegersMapNumberField.lean#L34-L47

import Mathlib
import Definitions.hex_d8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMemSpanRingOfIntegersMapNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatDescent

theorem GlobalTheory.FlatDescent.mem_of_mem_span_map :
    ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K') (n : ℕ)
    (N : Submodule (𝓞 K) (Fin n → K)) (w : Fin n → K),
    (fun i => j (w i)) ∈ Submodule.span (𝓞 K') ((fun (c : Fin n → K) i => j (c i)) '' (N : Set (Fin n → K))) → w ∈ N := by sorry
