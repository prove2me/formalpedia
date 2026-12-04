-- Prove2me | Theorems.hex_dd.hex_4a.Thm_GlobalTheory_ConjPlace_norm_intCast_lt_one_iff
-- name    : GlobalTheory.ConjPlace.norm_intCast_lt_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:18:11.653015+00:00
-- url     : https://prove2.me/theorems/dd4a74ce-a041-5194-b119-f296dd075ade
-- title:
--   Conj Place: norm int Cast lt one iff
-- statement:
--   The Conj Place construction uses the norm int Cast lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjugateEmbeddingsInduceDifferentPrimesSplit.lean#L25-L27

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

theorem GlobalTheory.ConjPlace.norm_intCast_lt_one_iff (q : ℕ) [Fact q.Prime] (n : ℤ) : ‖((n : ℤ) : ℂ_[q])‖ < 1 ↔ (q : ℤ) ∣ n := by sorry
