-- Prove2me | Theorems.hex_eb.hex_b4.Thm_GroundTheory_Automorphic_exists_finite_sum_eq_natCast_mul
-- name    : GroundTheory.Automorphic.exists_finite_sum_eq_natCast_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:32.112671+00:00
-- url     : https://prove2.me/theorems/ebb47c2b-c98a-58cc-bf59-6e5b8966a2a0
-- title:
--   Automorphic: exists finite sum eq nat Cast mul
-- statement:
--   The Automorphic construction uses the exists finite sum eq nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L181-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L181-L197

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}

theorem GroundTheory.Automorphic.exists_finite_sum_eq_natCast_mul (hM : 0 < M) {ι : Type*} (s : Finset ι)
    (y : ι → UPos n r → 𝔸[K]) (hy : ∀ i ∈ s, y i ∈ scaledUnipFD K n r M) (p : UPos n r) :
    ∃ a ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K,
      ((∑ i ∈ s, y i) p).2 = (M : FiniteAdeleRing (𝓞 K) K) * a := by sorry
