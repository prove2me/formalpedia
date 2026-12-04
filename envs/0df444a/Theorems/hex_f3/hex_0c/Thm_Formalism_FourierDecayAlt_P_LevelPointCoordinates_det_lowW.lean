-- Prove2me | Theorems.hex_f3.hex_0c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_det_lowW
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.det_lowW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:55.145815+00:00
-- url     : https://prove2.me/theorems/f30c8471-a3c4-5ff1-b163-80011a120578
-- title:
--   Level Point Coordinates: det low W
-- statement:
--   The Level Point Coordinates construction uses the det low W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetLowW.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetLowW.lean#L78-L85

import Definitions.hex_e3.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHB2
import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Definitions.hex_8b.hex_83.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBSupp
import Definitions.hex_f4.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetLowW
import Theorems.hex_73.hex_c8.Thm_Formalism_FourierDecayAlt_P_Ux10_det_lowW
import Theorems.hex_72.hex_03.Thm_Formalism_FourierDecayAlt_P_Ux3_det_lowW
import Theorems.hex_21.hex_c8.Thm_Formalism_FourierDecayAlt_P_Ux6_det_lowW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBQ
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.det_lowW {p : ℕ} (σ : Equiv.Perm (Fin p)) (v : U.LW σ → ℂ) : (U.lowW σ v).det = 1 := by sorry
