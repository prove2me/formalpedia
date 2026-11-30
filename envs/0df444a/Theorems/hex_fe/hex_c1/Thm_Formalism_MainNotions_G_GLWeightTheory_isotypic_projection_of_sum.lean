-- Prove2me | Theorems.hex_fe.hex_c1.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projection_of_sum
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_of_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:32:10.675048+00:00
-- url     : https://prove2.me/theorems/fec1cd54-e724-51d8-a7d5-05857c2d34b7
-- title:
--   GLWeight Theory: isotypic projection of sum
-- statement:
--   The GLWeight Theory construction uses the isotypic projection of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L59-L67

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_of_sum (e : (Fin n → ℤ) → Module.End K V) (he : ∀ mu, IsIsoProj E mu (e mu))
    (f : (Fin n → ℤ) →₀ V) (hf : ∀ ν, f ν ∈ isoSub E ν) (mu : Fin n → ℤ) :
    e mu (f.sum fun _ y => y) = f mu := by sorry
