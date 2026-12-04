-- Prove2me | Theorems.hex_de.hex_01.Thm_Formalism_FourierDecayAlt_P_cutSH_opClosed_of
-- name    : Formalism.FourierDecayAlt.P.cutSH_opClosed_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:28:06.838496+00:00
-- url     : https://prove2.me/theorems/de015258-a553-5e6c-a81d-1cb523827fd7
-- title:
--   P: cut SH op Closed of
-- statement:
--   The P construction uses the cut SH op Closed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHOpClosed.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHOpClosed.lean#L189-L192

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d3.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamAlg
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_9b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHRepLin
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
import Definitions.hex_e5.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHOpClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
noncomputable section

theorem Formalism.FourierDecayAlt.P.cutSH_opClosed_of (h2 : Formalism.FourierDecayAlt.P.CutSH.FamAlg) (h3 : Formalism.FourierDecayAlt.P.CutSH.FamDeriv)
    (h4 : Formalism.FourierDecayAlt.P.CutSH.RepLin) (h5 : Formalism.FourierDecayAlt.P.CutSH.FamJFDeriv) (h6 : Formalism.FourierDecayAlt.P.CutSH.CellTie) :
    Formalism.FourierDecayAlt.P.CutSH.OpClosed := by sorry
