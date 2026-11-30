-- Prove2me | Theorems.hex_e7.hex_43.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_herm_bvec_right
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.herm_bvec_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:38:20.645223+00:00
-- url     : https://prove2.me/theorems/e743051c-b0ad-57f4-8ec1-77dccd15f2c1
-- title:
--   Vandermonde Polynomial Integral: herm bvec right
-- statement:
--   The Vandermonde Polynomial Integral construction uses the herm bvec right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerMatrixFirstLineZero.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerMatrixFirstLineZero.lean#L43-L52

import Definitions.hex_e7.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoeffOfValues
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_7b.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsotropicNormalFormFullStatement
import Definitions.hex_84.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangularFactorMiddleRow
import Definitions.hex_f6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneAddProjectionMemIsotropicSet
import Definitions.hex_97.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThirdPolynomialExpansion
import Definitions.hex_33.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SignPermutationIdentity
import Definitions.hex_4f.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixFirstLineZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.SignAntidiagonal
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.herm_bvec_right (v : Fin (2 * r + k + 1) → ℂ) (p : Fin (2 * r + k + 1)) :
    herm (Hpk k r) v (bvec p) = WeylGroupFacts.sgn k r p * v (WeylGroupFacts.tau k r p) := by sorry
