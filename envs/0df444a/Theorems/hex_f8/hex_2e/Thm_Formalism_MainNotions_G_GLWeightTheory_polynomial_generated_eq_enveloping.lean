-- Prove2me | Theorems.hex_f8.hex_2e.Thm_Formalism_MainNotions_G_GLWeightTheory_polynomial_generated_eq_enveloping
-- name    : Formalism.MainNotions.G.GLWeightTheory.polynomial_generated_eq_enveloping
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:18:04.591951+00:00
-- url     : https://prove2.me/theorems/f82e99e3-1abc-4e77-9b87-3e29b77ede6e
-- title:
--   GLWeight Theory: polynomial generated eq enveloping
-- statement:
--   The GLWeight Theory construction uses the polynomial generated eq enveloping property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L134-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L134-L172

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
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)

theorem Formalism.MainNotions.G.GLWeightTheory.polynomial_generated_eq_enveloping (hDP : DividedPowerFormulaCharZero) (hBin : BinomialFormulaCharZero) (G : MvPolynomial (ι × Fin n) R) :
    polGenSub R LL S G = generatedSubmodule (glOps R n LL S) G := by sorry
