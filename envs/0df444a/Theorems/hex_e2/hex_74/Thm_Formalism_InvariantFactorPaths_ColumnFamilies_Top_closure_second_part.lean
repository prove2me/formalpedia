-- Prove2me | Theorems.hex_e2.hex_74.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_Top_closure_second_part
-- name    : Formalism.InvariantFactorPaths.ColumnFamilies.Top.closure_second_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:30:59.284638+00:00
-- url     : https://prove2.me/theorems/e274ec10-69f9-4a44-90f8-46f75297171a
-- title:
--   Top: closure second part
-- statement:
--   The Top construction uses the closure second part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/ClosureSecondPart.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/DualWeylCoordinates/ClosureSecondPart.lean#L14-L14

import Definitions.hex_d7.hex_a4.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_StripDataTensorColumnFamilies
import Definitions.hex_ea.hex_e7.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntSym
import Definitions.hex_96.hex_52.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_CntLam
import Definitions.hex_5f.hex_da.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SymStrip
import Definitions.hex_db.hex_08.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_SymDStrip
import Definitions.hex_73.hex_fe.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_LamStrip
import Definitions.hex_12.hex_a2.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_ClosureSecondPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.ColumnFamilies Formalism.InvariantFactorPaths.ColumnFamilies.Top

theorem Formalism.InvariantFactorPaths.ColumnFamilies.Top.closure_second_part : ClosureTensorPowers := by sorry
