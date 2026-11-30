-- Prove2me | Theorems.hex_f5.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_binomial_shifted_action
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomial_shifted_action
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:45:00.617626+00:00
-- url     : https://prove2.me/theorems/f500e26f-67d6-4302-9e2a-3c715029e404
-- title:
--   GLWeight Theory: binomial shifted action
-- statement:
--   The GLWeight Theory construction uses the binomial shifted action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalEigen.lean#L120-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemWeightSpaceIffDiagonalEigen.lean#L120-L127

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.binomial_shifted_action [CharZero K] (E : GLOps n K V) (a : Fin n) (m k : ℕ) :
    ActsByIntegralPolynomial E a (fun z => Ring.choose (z + (m : ℤ)) k) := by sorry
