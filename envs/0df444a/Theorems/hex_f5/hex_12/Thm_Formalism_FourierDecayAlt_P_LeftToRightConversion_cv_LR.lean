-- Prove2me | Theorems.hex_f5.hex_12.Thm_Formalism_FourierDecayAlt_P_LeftToRightConversion_cv_LR
-- name    : Formalism.FourierDecayAlt.P.LeftToRightConversion.cv_LR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T17:25:32.169188+00:00
-- url     : https://prove2.me/theorems/f512cb52-8ee8-487e-8ca2-24561b6ba014
-- title:
--   Left To Right Conversion: cv LR
-- statement:
--   The Left To Right Conversion construction uses the cv LR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftToRightConversion.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftToRightConversion.lean#L22-L33

import Definitions.hex_4c.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ListSumSplittings
import Definitions.hex_56.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftToRightConversion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftToRightConversion
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.Ux10 Formalism.FourierDecayAlt.P.SmoothnessOrderArithmetic
  Formalism.FourierDecayAlt.P.ListSumInequalities Formalism.FourierDecayAlt.P.ListSumSplittings
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.LeftToRightConversion.cv_LR {X g : Mat k r} (hg : g ∈ GV k r) (t : ℝ) :
    cv true X t g = cv false (-(g⁻¹ * X * g)) t g := by sorry
