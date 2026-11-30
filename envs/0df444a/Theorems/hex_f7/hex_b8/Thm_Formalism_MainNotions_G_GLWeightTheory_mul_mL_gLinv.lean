-- Prove2me | Theorems.hex_f7.hex_b8.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_mL_gLinv
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_mL_gLinv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:54.219141+00:00
-- url     : https://prove2.me/theorems/f7b8d18c-65aa-592a-8c35-4c654e01b0ed
-- title:
--   GLWeight Theory: mul m L g Linv
-- statement:
--   The GLWeight Theory construction uses the mul m L g Linv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L65-L77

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
variable {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [CommRing K] (j : R →+* K)
  (g0 g0inv : Matrix (Fin n) (Fin n) K)
variable {g0 g0inv}

theorem Formalism.MainNotions.G.GLWeightTheory.mul_mL_gLinv (h : g0 * g0inv = 1) :
    (mul_mL j h).mapMatrix (gLinv R n) = g0inv.map LaurentPolynomial.C := by sorry
