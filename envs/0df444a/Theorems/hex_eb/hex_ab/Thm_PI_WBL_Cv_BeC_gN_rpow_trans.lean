-- Prove2me | Theorems.hex_eb.hex_ab.Thm_PI_WBL_Cv_BeC_gN_rpow_trans
-- name    : PI.WBL.Cv.BeC.gN_rpow_trans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:06:07.349739+00:00
-- url     : https://prove2.me/theorems/ebab58ac-e82c-5f07-8731-24ce7d00f8ed
-- title:
--   Be C: g N rpow trans
-- statement:
--   The Be C construction uses the g N rpow trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/SumNonnegNorms.lean#L180-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/SumNonnegNorms.lean#L180-L198

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]

theorem PI.WBL.Cv.BeC.gN_rpow_trans {a : ℝ} (ha : 1 ≤ a) {x y : Mx k r} (hx : x ∈ UH (Hpk k r)) (hy : y ∈ UH (Hpk k r))
    (hyx : y⁻¹ * x ∈ UH (Hpk k r)) (he : y * (y⁻¹ * x) = x) :
    Formalism.FourierDecayAlt.B.gN (y⁻¹ * x) ^ (1 - a) ≤ Formalism.FourierDecayAlt.B.gN y ^ (a - 1) * Formalism.FourierDecayAlt.B.gN x ^ (1 - a) := by sorry
