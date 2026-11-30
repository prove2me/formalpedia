-- Prove2me | Theorems.hex_f1.hex_80.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_action_eq_derivation
-- name    : Formalism.MainNotions.G.GLWeightTheory.gl_action_eq_derivation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:36:40.304198+00:00
-- url     : https://prove2.me/theorems/f180385d-787b-5395-9166-a4ed4d3b522d
-- title:
--   GLWeight Theory: gl action eq derivation
-- statement:
--   The GLWeight Theory construction uses the gl action eq derivation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivationFinsetSumApply.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DerivationFinsetSumApply.lean#L31-L36

import Definitions.hex_00.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantIsotypicOrthogonal
import Definitions.hex_7e.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivationFinsetSumApply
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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.gl_action_eq_derivation (LL : Letters ι) (S : Set ι) (a b : Fin n) (F : MvPolynomial (ι × Fin n) K) :
    glAct K LL S a b F = glDerivation K LL S a b F := by sorry
