-- Prove2me | Theorems.hex_ff.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_equivariant_cyclic_to_hwv
-- name    : Formalism.MainNotions.G.GLWeightTheory.exists_equivariant_cyclic_to_hwv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:39.703152+00:00
-- url     : https://prove2.me/theorems/ff4ec3a5-da20-5eec-8b13-8f65cbfdc070
-- title:
--   GLWeight Theory: exists equivariant cyclic to hwv
-- statement:
--   The GLWeight Theory construction uses the exists equivariant cyclic to hwv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean#L11-L50

import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
import Definitions.hex_f0.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SchurInvariantProjectionTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.exists_equivariant_cyclic_to_hwv (D : Formalism.BasicNotions.D7) (h2 : adm2 D) {n : ℕ} {K V : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (E : GLOps n K V) (hE : IsGLRep E) (lam : Fin n → ℤ)
    (v0 v : V) (hv0 : IsHWV E lam v0) (hv : IsHWV E lam v) (hL : IsSubrepresentation E (cyclicSubmodule E v0)) :
    ∃ φ : cyclicSubmodule E v0 →ₗ[K] V, IsEquivariantMap (restrictRepresentation E _ hL) E φ ∧ φ ⟨v0, self_mem_cyclicSubmodule E v0⟩ = v := by sorry
