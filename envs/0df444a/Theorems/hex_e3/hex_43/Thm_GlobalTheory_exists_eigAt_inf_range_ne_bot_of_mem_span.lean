-- Prove2me | Theorems.hex_e3.hex_43.Thm_GlobalTheory_exists_eigAt_inf_range_ne_bot_of_mem_span
-- name    : GlobalTheory.exists_eigAt_inf_range_ne_bot_of_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:26.730613+00:00
-- url     : https://prove2.me/theorems/e3438d23-f8d0-5474-8f57-6c68c736ffc8
-- title:
--   Global Theory: exists eig At inf range ne bot of mem span
-- statement:
--   The Global Theory construction uses the exists eig At inf range ne bot of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigAtInfRangeNeBotOfMemSpan.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEigAtInfRangeNeBotOfMemSpan.lean#L31-L58

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepEigAtOfAnyFamily
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.exists_eigAt_inf_range_ne_bot_of_mem_span :
    ∀ {K V W I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module ℂ W] (σ : K →+* ℂ) (j : V →ₛₗ[σ] W) (op : I → Module.End K V) (T : I → Module.End ℂ W) (e : Module.End K V) (x : I → ℂ) (w : W), (∀ i v, T i (j v) = j (op i v)) → PairComm op → SplitOver op → (∀ i, Commute (op i) e) → w ∈ Submodule.span ℂ (j '' (LinearMap.range e : Set V)) → w ≠ 0 → (∀ i, T i w = x i • w) → ∃ y : I → K, (∀ i, σ (y i) = x i) ∧ eigAt op y ⊓ LinearMap.range e ≠ ⊥ := by sorry
