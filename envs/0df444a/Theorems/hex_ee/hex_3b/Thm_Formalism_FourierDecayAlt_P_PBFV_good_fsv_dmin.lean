-- Prove2me | Theorems.hex_ee.hex_3b.Thm_Formalism_FourierDecayAlt_P_PBFV_good_fsv_dmin
-- name    : Formalism.FourierDecayAlt.P.PBFV.good_fsv_dmin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:44:40.025101+00:00
-- url     : https://prove2.me/theorems/ee3be18f-f915-57b9-936b-f8669a3348f4
-- title:
--   PBFV: good fsv dmin
-- statement:
--   The PBFV construction uses the good fsv dmin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBFVnice.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBFVnice.lean#L137-L141

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBFV.good_fsv_dmin (Bs : RealPlaceData k r Wp Wq) (ε : ℝ) (s : ℂ) (h : 1 < r + 2) :
    JCx2.mnGood Bs ε (fun g => P5.fsv s (Dmin k r Bs.z Bs.z' g ⟨1, h⟩)) := by sorry
