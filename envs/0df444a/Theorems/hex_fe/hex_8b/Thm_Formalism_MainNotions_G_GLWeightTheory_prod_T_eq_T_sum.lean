-- Prove2me | Theorems.hex_fe.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_prod_T_eq_T_sum
-- name    : Formalism.MainNotions.G.GLWeightTheory.prod_T_eq_T_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:41:40.486038+00:00
-- url     : https://prove2.me/theorems/fe8bf83a-b3d9-4d21-ac2e-7f7c6fcf3904
-- title:
--   GLWeight Theory: prod T eq T sum
-- statement:
--   The GLWeight Theory construction uses the prod T eq T sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L106-L111

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_07.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GenericMatrixEvaluationDet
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
variable {R : Type} [CommRing R] {ι : Type} {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
  {k1 : Type} [CommRing k1]

theorem Formalism.MainNotions.G.GLWeightTheory.prod_T_eq_T_sum {B : Type*} [CommRing B] {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ v ∈ s, (LaurentPolynomial.T (f v) : LaurentPolynomial B) = LaurentPolynomial.T (∑ v ∈ s, f v) := by sorry
