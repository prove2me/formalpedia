-- Prove2me | Theorems.hex_e7.hex_5f.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projection_commutes_operators
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_commutes_operators
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:02.098146+00:00
-- url     : https://prove2.me/theorems/e75f95c2-a9d2-5791-8bd4-7ae97ae507e9
-- title:
--   GLWeight Theory: isotypic projection commutes operators
-- statement:
--   The GLWeight Theory construction uses the isotypic projection commutes operators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L30-L44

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

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_projection_commutes_operators (htop : (⨆ mu, isoSub E mu) = ⊤) (e : (Fin n → ℤ) → Module.End K V)
    (he : ∀ mu, IsIsoProj E mu (e mu)) (mu : Fin n → ℤ) (a b : Fin n) (x : V) :
    e mu (E a b x) = E a b (e mu x) := by sorry
