-- Prove2me | Theorems.hex_f1.hex_f0.Thm_Formalism_F_covolAntiSameRank
-- name    : Formalism.F.covolAntiSameRank
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T21:06:00.714717+00:00
-- url     : https://prove2.me/theorems/f1f0b7e1-eb1f-471e-92f3-49f838f13e3b
-- title:
--   F: covol Anti Same Rank
-- statement:
--   The F construction uses the covol Anti Same Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/ExistsSaturatedSlopeEqMuMax.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeSlopes/ExistsSaturatedSlopeEqMuMax.lean#L27-L27

import Definitions.hex_9d.hex_49.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolEqGram
import Definitions.hex_1a.hex_f7.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolPos
import Definitions.hex_56.hex_e1.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_CovolEqCovolume
import Definitions.hex_4d.hex_cf.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_GramDetLe
import Definitions.hex_f6.hex_ca.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopesBdd
import Definitions.hex_84.hex_4a.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopeLeMuMaxOf
import Definitions.hex_90.hex_74.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SlopeInequality
import Definitions.hex_f4.hex_2d.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DegQuot
import Definitions.hex_52.hex_c5.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_SaturationProperties
import Definitions.hex_63.hex_5a.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_ShortVector
import Definitions.hex_9a.hex_77.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_FiniteSaturated
import Definitions.hex_ea.hex_9e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_MuMaxAttained
import Definitions.hex_e1.hex_2a.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_MuMaxLeMin
import Definitions.hex_38.hex_a0.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_OrthSum
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.F

theorem Formalism.F.covolAntiSameRank : CovolAntiSameRank := by sorry
