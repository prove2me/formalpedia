-- Prove2me | Theorems.hex_fd.hex_96.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hpk_row_eI
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.hpk_row_eI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:03:25.315525+00:00
-- url     : https://prove2.me/theorems/fd96f288-aab3-551e-b4e1-7c43fc003f6d
-- title:
--   Level Point Coordinates: hpk row e I
-- statement:
--   The Level Point Coordinates construction uses the hpk row e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftRuleLevelPoint.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LeftRuleLevelPoint.lean#L20-L24

import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Definitions.hex_60.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HpkMulSingleEsI
import Definitions.hex_22.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeKeepsCharacter
import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_f3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocOfSmoothOnH
import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Theorems.hex_21.hex_66.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_hpk_row_eI
import Theorems.hex_cc.hex_e9.Thm_P2M_PI_MirrorSection__hpk_row_eI_d7a4b6370995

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.hpk_row_eI (l : Fin (2 * r + k + 1)) (c : Fin r) :
    Hpk k r (eI k r c) l = if l = esI k r c then 1 else 0 := by sorry
