-- Prove2me | Theorems.hex_fb.hex_97.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_sp_inv
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_sp_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:26.282569+00:00
-- url     : https://prove2.me/theorems/fb975f99-bf0e-4348-bf22-255138029121
-- title:
--   GLWeight Theory: mul sp inv
-- statement:
--   The GLWeight Theory construction uses the mul sp inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/GenericMatrixEvaluationDet.lean#L36-L41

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

theorem Formalism.MainNotions.G.GLWeightTheory.mul_sp_inv (h : g0 * g0inv = 1) :
    g0.det * mul_sp j g0 g0inv h (IsLocalization.Away.invSelf (S := GLCoord R n) (genMat R n).det) = 1 := by sorry
