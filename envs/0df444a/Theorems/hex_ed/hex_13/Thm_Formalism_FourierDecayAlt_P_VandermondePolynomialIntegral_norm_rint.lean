-- Prove2me | Theorems.hex_ed.hex_13.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_norm_rint
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.norm_rint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:53.95694+00:00
-- url     : https://prove2.me/theorems/ed130a17-8f15-5e16-9ffa-fbf59d9fb129
-- title:
--   Vandermonde Polynomial Integral: norm rint
-- statement:
--   The Vandermonde Polynomial Integral construction uses the norm rint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L234-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L234-L245

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.norm_rint (Bs : B.RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (x : B.Mat k r)
    (y : Mt k r × Mt k r) (hy : Matrix.of y.1 ∈ UWset k r Bs.z') :
    ‖rint Bs F x y‖ ≤ ‖F (x * Matrix.of y.2 * Matrix.of y.1)‖ := by sorry
