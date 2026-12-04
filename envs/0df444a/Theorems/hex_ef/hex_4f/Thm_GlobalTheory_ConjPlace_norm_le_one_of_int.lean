-- Prove2me | Theorems.hex_ef.hex_4f.Thm_GlobalTheory_ConjPlace_norm_le_one_of_int
-- name    : GlobalTheory.ConjPlace.norm_le_one_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:23:54.081213+00:00
-- url     : https://prove2.me/theorems/ef4fcd0d-b2a0-591d-8bef-2c9af5b34cde
-- title:
--   Conj Place: norm le one of int
-- statement:
--   The Conj Place construction uses the norm le one of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L16-L18

import Mathlib
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_a2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.ConjPlace

theorem GlobalTheory.ConjPlace.norm_le_one_of_int {q : ℕ} [Fact q.Prime] {K : Type} [Field K] (j : K →+* ℂ_[q]) (y : 𝓞 K) :
    ‖j (y : K)‖ ≤ 1 := by sorry
