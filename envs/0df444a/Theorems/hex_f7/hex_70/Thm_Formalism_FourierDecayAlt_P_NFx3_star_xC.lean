-- Prove2me | Theorems.hex_f7.hex_70.Thm_Formalism_FourierDecayAlt_P_NFx3_star_xC
-- name    : Formalism.FourierDecayAlt.P.NFx3.star_xC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:42.84734+00:00
-- url     : https://prove2.me/theorems/f7708f3b-c05f-55b4-be83-6de9ef232e59
-- title:
--   NFx3: star x C
-- statement:
--   The NFx3 construction uses the star x C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L731-L732
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L731-L732

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_ad.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xC
import Theorems.hex_82.hex_5f.Thm_Formalism_FourierDecayAlt_P_Mx6_star_xC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.NFx3.star_xC (P : M.Par) (ρ : M.Ty P) (Y : ℂ) : star (M.xC P ρ Y) = M.xC P ρ (star Y) := by sorry
