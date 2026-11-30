-- Prove2me | Theorems.hex_e5.hex_ef.Thm_Formalism_MainNotions_G_ExtremalProjector_projector_factor_mem_weight_space
-- name    : Formalism.MainNotions.G.ExtremalProjector.projector_factor_mem_weight_space
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:16.385303+00:00
-- url     : https://prove2.me/theorems/e5efcbac-8789-5288-83ee-8eff56199625
-- title:
--   Extremal Projector: projector factor mem weight space
-- statement:
--   The Extremal Projector construction uses the projector factor mem weight space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorFactorMemWeightSpace.lean#L61-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorFactorMemWeightSpace.lean#L61-L84

import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
import Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
import Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ExtremalProjector.projector_factor_mem_weight_space {E : GLOps n K V} (hs : OperatorsShiftWeightsByRoots E) (ν : Fin n → ℤ) (a b : Fin n) (c T : ℕ) (x : V)
    (hx : x ∈ weightSp E ν) : pf E a b c T x ∈ weightSp E ν := by sorry
