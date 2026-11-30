-- Prove2me | Theorems.hex_ef.hex_8a.Thm_GroundTheory_Automorphic_exists_finite_altPoint_eq_natCast_mul
-- name    : GroundTheory.Automorphic.exists_finite_altPoint_eq_natCast_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:01:30.648314+00:00
-- url     : https://prove2.me/theorems/ef8a9d9c-f15c-5edd-a96a-697057617e6b
-- title:
--   Automorphic: exists finite alt Point eq nat Cast mul
-- statement:
--   The Automorphic construction uses the exists finite alt Point eq nat Cast mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L199-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L199-L207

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

theorem GroundTheory.Automorphic.exists_finite_altPoint_eq_natCast_mul (hM : 0 < M) {k : ℕ} (y : Fin k → UPos n r → 𝔸[K])
    (hy : ∀ i, y i ∈ scaledUnipFD K n r M) (ε : Fin k → Bool) (p : UPos n r) :
    ∃ a ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K,
      ((altPoint y ε) p).2 = (M : FiniteAdeleRing (𝓞 K) K) * a := by sorry
