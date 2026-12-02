-- Prove2me | Theorems.hex_f6.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBM_embG_conj_mMap
-- name    : Formalism.FourierDecayAlt.P.PBM.embG_conj_mMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:03:58.869695+00:00
-- url     : https://prove2.me/theorems/f6f67b6d-8496-5a42-89b1-4e928193f027
-- title:
--   PBM: emb G conj m Map
-- statement:
--   The PBM construction uses the emb G conj m Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L350-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L350-L352

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.embG_conj_mMap (y y' : B.Mat k ρ) (hy : IsUnit y.det) (Z : Matrix (Fin j) (Fin j) ℂ) (γ : B.Mat k ρ) :
    (U.embG k j ρ y)⁻¹ * U.mMap k j ρ Z γ * U.embG k j ρ y' = U.mMap k j ρ Z (y⁻¹ * γ * y') := by sorry
