-- Prove2me | Theorems.hex_eb.hex_d1.Thm_Formalism_FourierDecayAlt_P_CutSE_rDSPair_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutSE.rDSPair_of_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:15:11.101269+00:00
-- url     : https://prove2.me/theorems/ebd1ad76-9a6b-5ebf-b887-a533b3caebe6
-- title:
--   Cut SE: r DSPair of cut
-- statement:
--   The Cut SE construction uses the r DSPair of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPair.lean#L115-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPair.lean#L115-L209

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_5a.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDResRad
import Definitions.hex_b2.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportInClassGeneral
import Definitions.hex_76.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rDSPair_of_cut (hSw : RDSPIpSwap) (hE : RDSPEOm) (hZ : RDSPZeroR) (hX : RDSPExh) (hM : RDSPJFMem)
    (hO : RDSPOp) (hL : RDSPLoc) : RDSPair := by sorry
