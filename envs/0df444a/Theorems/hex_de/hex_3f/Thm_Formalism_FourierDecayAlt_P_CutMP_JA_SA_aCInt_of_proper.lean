-- Prove2me | Theorems.hex_de.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_aCInt_of_proper
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.aCInt_of_proper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:12.467437+00:00
-- url     : https://prove2.me/theorems/de3fccde-e5a7-5b3e-9ee6-b40f2f8a2c59
-- title:
--   SA: a CInt of proper
-- statement:
--   The SA construction uses the a CInt of proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACInt.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACInt.lean#L14-L44

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_3d.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACProper
import Definitions.hex_bb.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.aCInt_of_proper (hP : ACProper) : ACInt := by sorry
